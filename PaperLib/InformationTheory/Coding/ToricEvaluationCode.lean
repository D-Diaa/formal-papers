/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Tropical.NewtonPolytope
public import PaperLib.Combinatorics.LatticePolytope.Ehrhart
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import PaperLib.RingTheory.MvPolynomial.CombinatorialNullstellensatz

/-!
# Polytope Monomial Spaces and Toric Evaluation Codes

This module develops the algebraic and coding-theoretic foundations of polytope-supported
multivariate polynomial spaces and toric evaluation codes over arbitrary fields and commutative
semirings, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Polytope monomial spaces**: for `P ⊆ ℝ^ι`, `CodingTheory.polytopePolySpace K P` is the
   `K`-submodule of `MvPolynomial ι K` spanned by monomials `MvPolynomial.monomial u 1` whose real
   exponent vector `MvPolynomial.exponentCast u` belongs to `P`. We establish support
   characterization (`CodingTheory.mem_polytopePolySpace_iff`), monotonicity, Newton polytope
   containment for convex `P` (`CodingTheory.newtonPolytope_subset_of_mem_polytopePolySpace`),
   Minkowski-sum multiplicativity (`CodingTheory.mul_mem_polytopePolySpace_add`), the canonical
   monomial basis `CodingTheory.polytopePolySpaceBasis`, and dimension equality with lattice-point
   and Ehrhart counts (`CodingTheory.finrank_polytopePolySpace_eq_ncard`,
   `CodingTheory.finrank_polytopePolySpace_eq_ehrCount`) when `P` is bounded.
2. **Toric evaluation map and linear code**: for evaluation points `p : κ → (ι → Kˣ)` on the
   algebraic torus `(Kˣ)^ι`, `CodingTheory.toricEvalLinearMap K p` evaluates multivariate
   polynomials at `p`, and `CodingTheory.toricEvalCode K P p : TauCeti.LinearCode K κ` is the
   image of `CodingTheory.polytopePolySpace K P` under evaluation.
3. **Box injectivity, dimension, and minimum Hamming distance**: using Alon's Combinatorial
   Nullstellensatz (`MvPolynomial.exists_eval_ne_zero_of_coeff_ne_zero`), any polynomial over an
   integral domain supported in an integer box `[a, b]` that vanishes on a Cartesian torus grid
   `∏ i, S i` with `b i - a i < (S i).card` vanishes identically
   (`CodingTheory.eq_zero_of_support_subset_box_of_eval_eq_zero`). Consequently, when `P ⊆ [a, b]`
   and `Set.range p` contains such a grid, the restricted evaluation map is injective, preserving
   dimension, and the minimum Hamming distance is governed by the supremum evaluation root count of
   nonzero polynomials in `polytopePolySpace K P` (`CodingTheory.hammingMinDist_toricEvalCode_eq`).
4. **Explicit witnesses**: a `[3, 2, 2]_ℚ` Reed–Solomon toric evaluation code over `ℚ`
   (`CodingTheory.reedSolomonToricCode_rat_witness`) and a sharpness witness for the strict
   box-cardinality bound `b i - a i < (S i).card` (`CodingTheory.boxCard_sharpness_rat_witness`).

## Main definitions

* `CodingTheory.polytopePolySpace`: the `K`-submodule of `MvPolynomial ι K` spanned by monomials
  with exponent vectors casting into `P ⊆ ι → ℝ`.
* `CodingTheory.polytopePolySpaceBasis`: the canonical monomial `Module.Basis` of
  `polytopePolySpace K P`.
* `CodingTheory.toricEvalLinearMap`: the `K`-linear evaluation map on `MvPolynomial ι K` at
  torus points `p : κ → (ι → Kˣ)`.
* `CodingTheory.toricEvalCode`: the toric evaluation code `TauCeti.LinearCode K κ` obtained as the
  range of `toricEvalLinearMap K p` restricted to `polytopePolySpace K P`.

## Main results

* **Polytope monomial space API**: `CodingTheory.polytopePolySpace_def`,
  `CodingTheory.zero_mem_polytopePolySpace`, `CodingTheory.add_mem_polytopePolySpace`,
  `CodingTheory.smul_mem_polytopePolySpace`, `CodingTheory.monomial_one_mem_polytopePolySpace`,
  `CodingTheory.monomial_mem_polytopePolySpace`, `CodingTheory.mem_polytopePolySpace_iff`,
  `CodingTheory.polytopePolySpace_mono`, `CodingTheory.polytopePolySpace_empty`,
  `CodingTheory.newtonPolytope_subset_of_mem_polytopePolySpace`,
  `CodingTheory.mul_mem_polytopePolySpace_add`, `CodingTheory.finite_exponentSet_of_isBounded`,
  `CodingTheory.polytopePolySpaceBasis_apply`, `CodingTheory.finite_polytopePolySpace_of_isBounded`,
  `CodingTheory.finrank_polytopePolySpace_eq_ncard`,
  `CodingTheory.finrank_polytopePolySpace_eq_ehrCount`.
* **Toric evaluation API**: `CodingTheory.toricEvalLinearMap_def`,
  `CodingTheory.toricEvalLinearMap_apply`, `CodingTheory.toricEvalLinearMap_monomial`,
  `CodingTheory.toricEvalCode_def`, `CodingTheory.mem_toricEvalCode_iff`,
  `CodingTheory.toricEvalCode_mono`.
* **Box injectivity and dimension preservation**:
  `CodingTheory.eq_zero_of_support_subset_box_of_eval_eq_zero`,
  `CodingTheory.ker_toricEvalLinearMap_domRestrict_eq_bot`,
  `CodingTheory.injective_toricEvalLinearMap_domRestrict`,
  `CodingTheory.finrank_toricEvalCode_eq_finrank_polytopePolySpace`,
  `CodingTheory.finrank_toricEvalCode_eq_ncard`, `CodingTheory.finrank_toricEvalCode_eq_ehrCount`.
* **Hamming weight and minimum distance**: `CodingTheory.toricEvalCode_ne_bot`,
  `CodingTheory.hammingNorm_toricEvalLinearMap`,
  `CodingTheory.hammingNorm_codeword_eq_card_sub_roots`,
  `CodingTheory.le_hammingNorm_toricEvalCode_iff`,
  `CodingTheory.le_hammingNorm_toricEvalCode_iff_of_le`,
  `CodingTheory.le_hammingMinDist_toricEvalCode_iff`,
  `CodingTheory.le_hammingMinDist_toricEvalCode_iff_of_le`,
  `CodingTheory.hammingMinDist_toricEvalCode_eq`.
* **Concrete witnesses**: `CodingTheory.reedSolomonToricCode_rat_witness`,
  `CodingTheory.boxCard_sharpness_rat_witness`.

## References

* J. P. Hansen, *Toric varieties Hirzebruch surfaces and error-correcting codes*, Applicable Algebra
  in Engineering, Communication and Computing **13** (2002), 289–300,
  `doi:10.1007/s00200-002-0106-0`.
* J. Little and H. Schenck, *Toric surface codes and Minkowski sums*, SIAM Journal on Discrete
  Mathematics **20** (2006), no. 4, 999–1014, `doi:10.1137/050637054`.
* N. Alon, *Combinatorial Nullstellensatz*, Combinatorics, Probability and Computing **8** (1999),
  7–29, `doi:10.1017/S0963548398003411`.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University Press,
  Cambridge, 2003, ISBN 978-0-521-78280-7, Zbl 1099.94030.
* S. Lin and D. J. Costello, *Error Control Coding*, 2nd ed., Pearson Prentice Hall, 2004,
  ISBN 978-0-13-042672-7, Zbl 1310.94180.

## Tags

toric code, evaluation code, polytope monomial space, Newton polytope, Ehrhart count,
Combinatorial Nullstellensatz, Hamming distance
-/

public section

open scoped Pointwise

namespace CodingTheory

/-! ### Polytope monomial spaces -/

section PolytopePolySpace

variable (K : Type*) [CommSemiring K] {ι : Type*}

/-- The `K`-subspace of `MvPolynomial ι K` spanned by all monomials `MvPolynomial.monomial u 1`
whose real exponent vector `MvPolynomial.exponentCast u` lies in `P ⊆ ℝ^ι`. -/
@[expose] noncomputable def polytopePolySpace (P : Set (ι → ℝ)) :
    Submodule K (MvPolynomial ι K) :=
  Submodule.span K
    {f : MvPolynomial ι K | ∃ u : ι →₀ ℕ, MvPolynomial.exponentCast u ∈ P ∧
      f = MvPolynomial.monomial u (1 : K)}

/-- Definitional characterization of `CodingTheory.polytopePolySpace`. -/
theorem polytopePolySpace_def (P : Set (ι → ℝ)) :
    polytopePolySpace K P =
      Submodule.span K
        {f : MvPolynomial ι K | ∃ u : ι →₀ ℕ, MvPolynomial.exponentCast u ∈ P ∧
          f = MvPolynomial.monomial u (1 : K)} := rfl

variable {K}

/-- The zero polynomial belongs to `polytopePolySpace K P`. -/
theorem zero_mem_polytopePolySpace (P : Set (ι → ℝ)) :
    (0 : MvPolynomial ι K) ∈ polytopePolySpace K P :=
  (polytopePolySpace K P).zero_mem

/-- `polytopePolySpace K P` is closed under addition. -/
theorem add_mem_polytopePolySpace {P : Set (ι → ℝ)} {f g : MvPolynomial ι K}
    (hf : f ∈ polytopePolySpace K P) (hg : g ∈ polytopePolySpace K P) :
    f + g ∈ polytopePolySpace K P :=
  (polytopePolySpace K P).add_mem hf hg

/-- `polytopePolySpace K P` is closed under scalar multiplication. -/
theorem smul_mem_polytopePolySpace {P : Set (ι → ℝ)} (c : K) {f : MvPolynomial ι K}
    (hf : f ∈ polytopePolySpace K P) :
    c • f ∈ polytopePolySpace K P :=
  (polytopePolySpace K P).smul_mem c hf

/-- A unit monomial `MvPolynomial.monomial u 1` belongs to `polytopePolySpace K P` whenever
`MvPolynomial.exponentCast u ∈ P`. -/
theorem monomial_one_mem_polytopePolySpace {P : Set (ι → ℝ)} {u : ι →₀ ℕ}
    (hu : MvPolynomial.exponentCast u ∈ P) :
    MvPolynomial.monomial u (1 : K) ∈ polytopePolySpace K P :=
  Submodule.subset_span ⟨u, hu, rfl⟩

/-- Any monomial `MvPolynomial.monomial u c` belongs to `polytopePolySpace K P` whenever
`MvPolynomial.exponentCast u ∈ P`. -/
theorem monomial_mem_polytopePolySpace {P : Set (ι → ℝ)} {u : ι →₀ ℕ}
    (hu : MvPolynomial.exponentCast u ∈ P) (c : K) :
    MvPolynomial.monomial u c ∈ polytopePolySpace K P := by
  have hsmul : c • MvPolynomial.monomial u (1 : K) = MvPolynomial.monomial u c := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [← hsmul]
  exact Submodule.smul_mem _ c (monomial_one_mem_polytopePolySpace hu)

/-- A multivariate polynomial belongs to `polytopePolySpace K P` if and only if every exponent
vector in its support casts into `P`. -/
@[simp, grind =]
theorem mem_polytopePolySpace_iff {P : Set (ι → ℝ)} {f : MvPolynomial ι K} :
    f ∈ polytopePolySpace K P ↔ ∀ u ∈ f.support, MvPolynomial.exponentCast u ∈ P := by
  classical
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · induction hf using Submodule.span_induction with
    | mem g hg =>
      rcases hg with ⟨u, hu, rfl⟩
      intro v hv
      exact (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hv)) ▸ hu
    | zero =>
      intro u hu
      simp at hu
    | add g₁ g₂ _ _ ih₁ ih₂ =>
      intro u hu
      rcases Finset.mem_union.mp (MvPolynomial.support_add hu) with h₁ | h₂
      · exact ih₁ u h₁
      · exact ih₂ u h₂
    | smul c g _ ih =>
      intro u hu
      exact ih u (Finsupp.support_smul hu)
  · rw [f.as_sum]
    exact Submodule.sum_mem _ fun u hu ↦ monomial_mem_polytopePolySpace (hf u hu) (f.coeff u)

/-- Inclusion of sets `P ⊆ Q` induces inclusion of polytope monomial spaces. -/
theorem polytopePolySpace_mono {P Q : Set (ι → ℝ)} (hPQ : P ⊆ Q) :
    polytopePolySpace K P ≤ polytopePolySpace K Q := by
  intro f hf
  rw [mem_polytopePolySpace_iff] at hf ⊢
  exact fun u hu ↦ hPQ (hf u hu)

/-- The polytope monomial space associated to the empty set is `⊥`. -/
@[simp, grind =]
theorem polytopePolySpace_empty : polytopePolySpace K (∅ : Set (ι → ℝ)) = ⊥ := by
  ext f
  simp only [mem_polytopePolySpace_iff, Set.mem_empty_iff_false, imp_false, Submodule.mem_bot]
  exact ⟨fun h ↦ MvPolynomial.support_eq_empty.mp (Finset.eq_empty_of_forall_notMem h),
    fun h u hu ↦ by simp [h] at hu⟩

/-- If `P` is convex and `f ∈ polytopePolySpace K P`, then the Newton polytope of `f` is
contained in `P`. -/
theorem newtonPolytope_subset_of_mem_polytopePolySpace
    {P : Set (ι → ℝ)} (hP : Convex ℝ P) {f : MvPolynomial ι K}
    (hf : f ∈ polytopePolySpace K P) :
    f.newtonPolytope ⊆ P := by
  refine convexHull_min ?_ hP
  rintro x ⟨u, hu, rfl⟩
  exact mem_polytopePolySpace_iff.mp hf u hu

/-- The product of polynomials supported in `P` and `Q` is supported in the Minkowski sum
`P + Q`. -/
theorem mul_mem_polytopePolySpace_add
    {P Q : Set (ι → ℝ)} {f g : MvPolynomial ι K}
    (hf : f ∈ polytopePolySpace K P) (hg : g ∈ polytopePolySpace K Q) :
    f * g ∈ polytopePolySpace K (P + Q) := by
  rw [mem_polytopePolySpace_iff] at hf hg ⊢
  intro w hw
  have hsub := MvPolynomial.exponentSupport_mul_subset f g
    (MvPolynomial.exponentCast_mem_exponentSupport_iff.mpr hw)
  rcases Set.mem_add.mp hsub with ⟨x, hx, y, hy, hxy⟩
  rcases (MvPolynomial.mem_exponentSupport_iff.mp hx) with ⟨u, hu, rfl⟩
  rcases (MvPolynomial.mem_exponentSupport_iff.mp hy) with ⟨v, hv, rfl⟩
  rw [← hxy]
  exact Set.add_mem_add (hf u hu) (hg v hv)

private def natCastIntVec {ι : Type*} (u : ι →₀ ℕ) : ι → ℤ :=
  fun i ↦ (u i : ℤ)

private lemma natCastIntVec_injective {ι : Type*} : Function.Injective (natCastIntVec (ι := ι)) :=
  fun _ _ h ↦ Finsupp.ext fun i ↦ Nat.cast_injective (congrFun h i)

/-- For a bounded set `P ⊆ ℝ^ι` with `ι` finite, only finitely many monomial exponent vectors
`u : ι →₀ ℕ` cast into `P`. -/
theorem finite_exponentSet_of_isBounded [Finite ι] {P : Set (ι → ℝ)}
    (hP : Bornology.IsBounded P) :
    {u : ι →₀ ℕ | MvPolynomial.exponentCast u ∈ P}.Finite := by
  have hlat : (LatticePolytope.latticeSet P 1).Finite :=
    LatticePolytope.finite_latticeSet_of_isBounded hP 1
  refine (hlat.preimage natCastIntVec_injective.injOn).subset fun u hu ↦ ?_
  rw [Set.mem_preimage, LatticePolytope.mem_latticeSet, Nat.cast_one, one_smul]
  exact hu

variable (K) in
/-- Canonical `K`-basis of `polytopePolySpace K P` indexed by exponent vectors `u : ι →₀ ℕ`
whose real cast lies in `P`. -/
@[expose] noncomputable def polytopePolySpaceBasis (P : Set (ι → ℝ)) :
    Module.Basis {u : ι →₀ ℕ // MvPolynomial.exponentCast u ∈ P} K (polytopePolySpace K P) :=
  Module.Basis.mk
    (v := fun u ↦ ⟨MvPolynomial.monomial u.1 (1 : K), monomial_one_mem_polytopePolySpace u.2⟩)
    (by
      have hli : LinearIndependent K
          ((polytopePolySpace K P).subtype ∘
            fun u : {u : ι →₀ ℕ // MvPolynomial.exponentCast u ∈ P} ↦
              (⟨MvPolynomial.monomial u.1 (1 : K),
                monomial_one_mem_polytopePolySpace u.2⟩ : polytopePolySpace K P)) := by
        have hcomp :
            ((polytopePolySpace K P).subtype ∘
              fun u : {u : ι →₀ ℕ // MvPolynomial.exponentCast u ∈ P} ↦
                (⟨MvPolynomial.monomial u.1 (1 : K),
                  monomial_one_mem_polytopePolySpace u.2⟩ : polytopePolySpace K P)) =
            (MvPolynomial.basisMonomials ι K) ∘ Subtype.val := by
          ext u
          simp [MvPolynomial.coe_basisMonomials]
        rw [hcomp]
        exact (MvPolynomial.basisMonomials ι K).linearIndependent.comp
          Subtype.val Subtype.val_injective
      exact hli.of_comp)
    (by
      rintro ⟨f, hf⟩ -
      have hf' := mem_polytopePolySpace_iff.mp hf
      have hf_sum : f = ∑ u ∈ f.support.attach,
          f.coeff u.1 • MvPolynomial.monomial u.1 (1 : K) := by
        conv_lhs => rw [f.as_sum]
        rw [← Finset.sum_attach]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      have hsub_eq : (⟨f, hf⟩ : polytopePolySpace K P) =
          ∑ u ∈ f.support.attach,
            f.coeff u.1 •
              (⟨MvPolynomial.monomial u.1 (1 : K),
                monomial_one_mem_polytopePolySpace (hf' u.1 u.2)⟩ :
                polytopePolySpace K P) := by
        ext1
        simp only [Submodule.coe_sum, Submodule.coe_smul]
        exact hf_sum
      rw [hsub_eq]
      refine Submodule.sum_mem _ fun u _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨⟨u.1, hf' u.1 u.2⟩, rfl⟩)

/-- Evaluation of `polytopePolySpaceBasis` on an exponent vector in `P`. -/
@[simp, grind =]
theorem polytopePolySpaceBasis_apply (P : Set (ι → ℝ))
    (u : {u : ι →₀ ℕ // MvPolynomial.exponentCast u ∈ P}) :
    (polytopePolySpaceBasis K P u : MvPolynomial ι K) = MvPolynomial.monomial u.1 (1 : K) := by
  simp [polytopePolySpaceBasis]

/-- When `ι` is finite and `P` is bounded, `polytopePolySpace K P` is a finite `K`-module. -/
theorem finite_polytopePolySpace_of_isBounded [Finite ι] {P : Set (ι → ℝ)}
    (hP : Bornology.IsBounded P) :
    Module.Finite K (polytopePolySpace K P) := by
  have : Finite {u : ι →₀ ℕ // MvPolynomial.exponentCast u ∈ P} :=
    Set.finite_coe_iff.mpr (finite_exponentSet_of_isBounded hP)
  exact Module.Finite.of_basis (polytopePolySpaceBasis K P)

/-- Over a field `F` and finite variable set `ι`, the dimension of `polytopePolySpace F P` for a
bounded set `P` equals the number of exponent vectors `u : ι →₀ ℕ` casting into `P`. -/
theorem finrank_polytopePolySpace_eq_ncard {F : Type*} [Field F] [Finite ι]
    {P : Set (ι → ℝ)} (hP : Bornology.IsBounded P) :
    Module.finrank F (polytopePolySpace F P) =
      Set.ncard {u : ι →₀ ℕ | MvPolynomial.exponentCast u ∈ P} := by
  have : Finite {u : ι →₀ ℕ // MvPolynomial.exponentCast u ∈ P} :=
    Set.finite_coe_iff.mpr (finite_exponentSet_of_isBounded hP)
  rw [Module.finrank_eq_nat_card_basis (polytopePolySpaceBasis F P), ← Nat.card_coe_set_eq]
  rfl

/-- When `P` is bounded and contained in the nonnegative orthant `{x | ∀ j, 0 ≤ x j}`, the
dimension of `polytopePolySpace F P` equals the Ehrhart lattice-point count
`LatticePolytope.ehrCount P 1`. -/
theorem finrank_polytopePolySpace_eq_ehrCount {F : Type*} [Field F] [Finite ι]
    {P : Set (ι → ℝ)} (hP : Bornology.IsBounded P)
    (hnonneg : P ⊆ {x : ι → ℝ | ∀ j, 0 ≤ x j}) :
    Module.finrank F (polytopePolySpace F P) = LatticePolytope.ehrCount P 1 := by
  have := Fintype.ofFinite ι
  rw [finrank_polytopePolySpace_eq_ncard (F := F) hP, LatticePolytope.ehrCount_def]
  have himg : (natCastIntVec (ι := ι)) '' {u : ι →₀ ℕ | MvPolynomial.exponentCast u ∈ P} =
      LatticePolytope.latticeSet P 1 := by
    ext z
    simp only [Set.mem_image, Set.mem_ofPred_eq, LatticePolytope.mem_latticeSet, Nat.cast_one,
      one_smul]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, hu, rfl⟩
      exact hu
    · intro hz
      have hz_nonneg : ∀ j, 0 ≤ z j := by
        intro j
        have h0 : (0 : ℝ) ≤ (z j : ℝ) := hnonneg hz j
        exact_mod_cast h0
      let u : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ (z j).toNat
      have hu_eq : natCastIntVec u = z := funext fun j ↦ by
        change ((z j).toNat : ℤ) = z j
        exact Int.toNat_of_nonneg (hz_nonneg j)
      refine ⟨u, ?_, hu_eq⟩
      have hcast : MvPolynomial.exponentCast u = fun j ↦ (z j : ℝ) := funext fun j ↦ by
        change (((z j).toNat : ℤ) : ℝ) = (z j : ℝ)
        exact congrArg Int.cast (Int.toNat_of_nonneg (hz_nonneg j))
      rwa [hcast]
  rw [← himg, (natCastIntVec_injective.injOn).ncard_image]

end PolytopePolySpace

/-! ### Toric evaluation map and linear code -/

section ToricEvaluation

variable (K : Type*) [CommSemiring K] {ι κ : Type*}

/-- The `K`-linear evaluation map sending a multivariate polynomial `f : MvPolynomial ι K` to its
tuple of values `fun j ↦ MvPolynomial.eval (fun i ↦ (p j i : K)) f` at points `p : κ → (ι → Kˣ)`
in the algebraic torus `(Kˣ)^ι`. -/
@[expose] def toricEvalLinearMap (p : κ → (ι → Kˣ)) : MvPolynomial ι K →ₗ[K] (κ → K) where
  toFun f j := MvPolynomial.eval (fun i ↦ (p j i : K)) f
  map_add' _ _ := funext fun _ ↦ MvPolynomial.eval_add
  map_smul' c f := funext fun j ↦ by
    simp only [MvPolynomial.smul_eq_C_mul, MvPolynomial.eval_mul, MvPolynomial.eval_C,
      RingHom.id_apply, Pi.smul_apply, smul_eq_mul]

/-- Definitional characterization of `CodingTheory.toricEvalLinearMap`. -/
theorem toricEvalLinearMap_def (p : κ → (ι → Kˣ)) :
    toricEvalLinearMap K p =
      { toFun := fun f j ↦ MvPolynomial.eval (fun i ↦ (p j i : K)) f
        map_add' := (toricEvalLinearMap K p).map_add'
        map_smul' := (toricEvalLinearMap K p).map_smul' } := rfl

/-- Evaluation formula for `CodingTheory.toricEvalLinearMap`. -/
@[simp, grind =]
theorem toricEvalLinearMap_apply (p : κ → (ι → Kˣ)) (f : MvPolynomial ι K) (j : κ) :
    toricEvalLinearMap K p f j = MvPolynomial.eval (fun i ↦ (p j i : K)) f := rfl

/-- Evaluation of a monomial under `CodingTheory.toricEvalLinearMap`. -/
theorem toricEvalLinearMap_monomial (p : κ → (ι → Kˣ)) (u : ι →₀ ℕ) (c : K) (j : κ) :
    toricEvalLinearMap K p (MvPolynomial.monomial u c) j =
      c * u.prod fun i k ↦ (p j i : K) ^ k := by
  simp [toricEvalLinearMap_apply, MvPolynomial.eval_monomial]

/-- The **toric evaluation code** associated to a set `P ⊆ ℝ^ι` and evaluation points
`p : κ → (ι → Kˣ)` in `(Kˣ)^ι`, defined as the image of `polytopePolySpace K P` under
`toricEvalLinearMap K p`. -/
@[expose] noncomputable def toricEvalCode (P : Set (ι → ℝ)) (p : κ → (ι → Kˣ)) :
    TauCeti.LinearCode K κ :=
  LinearMap.range ((toricEvalLinearMap K p).domRestrict (polytopePolySpace K P))

/-- Definitional characterization of `CodingTheory.toricEvalCode`. -/
theorem toricEvalCode_def (P : Set (ι → ℝ)) (p : κ → (ι → Kˣ)) :
    toricEvalCode K P p =
      LinearMap.range ((toricEvalLinearMap K p).domRestrict (polytopePolySpace K P)) := rfl

variable {K}

/-- Membership characterization for `CodingTheory.toricEvalCode`. -/
@[simp, grind =]
theorem mem_toricEvalCode_iff {P : Set (ι → ℝ)} {p : κ → (ι → Kˣ)} {c : κ → K} :
    c ∈ toricEvalCode K P p ↔
      ∃ f ∈ polytopePolySpace K P, ∀ j, MvPolynomial.eval (fun i ↦ (p j i : K)) f = c j := by
  rw [toricEvalCode_def, LinearMap.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨f, hf⟩, rfl⟩
    exact ⟨f, hf, fun _ ↦ rfl⟩
  · rintro ⟨f, hf, hfc⟩
    exact ⟨⟨f, hf⟩, funext hfc⟩

/-- Monotonicity of `CodingTheory.toricEvalCode` with respect to set inclusion `P ⊆ Q`. -/
theorem toricEvalCode_mono {P Q : Set (ι → ℝ)} (hPQ : P ⊆ Q) (p : κ → (ι → Kˣ)) :
    toricEvalCode K P p ≤ toricEvalCode K Q p := by
  intro c hc
  rcases mem_toricEvalCode_iff.mp hc with ⟨f, hf, hfc⟩
  exact mem_toricEvalCode_iff.mpr ⟨f, polytopePolySpace_mono hPQ hf, hfc⟩

end ToricEvaluation

/-! ### Box injectivity, dimension, and minimum Hamming distance -/

section BoxInjectivityAndDistance

/-- **Box Vanishing Theorem via Combinatorial Nullstellensatz**: over an integral domain `R`
(in particular any field) with finite variable set `ι`, if every exponent vector `u ∈ f.support`
lies in the integer box `[a, b]` (`a i ≤ u i ≤ b i`) and `f` vanishes at every point of a
Cartesian torus grid `Fintype.piFinset S` with `b i - a i < (S i).card`, then `f = 0`. -/
theorem eq_zero_of_support_subset_box_of_eval_eq_zero {R ι : Type*} [CommRing R] [IsDomain R]
    [Fintype ι] [DecidableEq ι] {f : MvPolynomial ι R} {a b : ι → ℕ}
    (hsupp : ∀ u ∈ f.support, ∀ i, a i ≤ u i ∧ u i ≤ b i)
    {S : ι → Finset Rˣ} (hS : ∀ i, b i - a i < (S i).card)
    (heval : ∀ x ∈ Fintype.piFinset S, MvPolynomial.eval (fun i ↦ (x i : R)) f = 0) :
    f = 0 := by
  by_contra hf0
  -- Step 1: Factor out the lower-corner monomial `X^a` so the quotient `g` is supported in `[0, b -
  -- a]`.
  let a₀ : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm a
  let g : MvPolynomial ι R := ∑ u ∈ f.support, MvPolynomial.monomial (u - a₀) (f.coeff u)
  have hfg : f = MvPolynomial.monomial a₀ (1 : R) * g := by
    conv_lhs => rw [f.as_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [MvPolynomial.monomial_mul_monomial, one_mul]
    have hsum_u : a₀ + (u - a₀) = u := Finsupp.ext fun i ↦ by
      have hai : a i ≤ u i := (hsupp u hu i).1
      change a i + (u i - a i) = u i
      exact Nat.add_sub_of_le hai
    rw [hsum_u]
  have hg0 : g ≠ 0 := by
    intro hg
    rw [hfg, hg, mul_zero] at hf0
    exact hf0 rfl
  -- Step 2: Transfer vanishing on the torus grid from `f` to `g` and bound the support of `g`.
  have hg_eval : ∀ x ∈ Fintype.piFinset S, MvPolynomial.eval (fun i ↦ (x i : R)) g = 0 := by
    intro x hx
    have h0 := heval x hx
    rw [hfg, MvPolynomial.eval_mul] at h0
    have hmon_ne :
        MvPolynomial.eval (fun i ↦ (x i : R)) (MvPolynomial.monomial a₀ (1 : R)) ≠ 0 := by
      rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (Units.ne_zero (x i))
    exact (mul_eq_zero.mp h0).resolve_left hmon_ne
  have hg_supp_sub : ∀ v ∈ g.support, ∀ i, v i ≤ b i - a i := by
    intro v hv i
    have hv_mem :
        v ∈ f.support.biUnion fun u ↦ (MvPolynomial.monomial (u - a₀) (f.coeff u)).support :=
      MvPolynomial.support_sum hv
    rcases Finset.mem_biUnion.mp hv_mem with ⟨u, hu, hvu⟩
    have hvu_eq : v = u - a₀ := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hvu)
    have hbi : u i ≤ b i := (hsupp u hu i).2
    rw [hvu_eq]
    change u i - a i ≤ b i - a i
    exact Nat.sub_le_sub_right hbi (a i)
  -- Step 3: Pick a maximum-total-degree monomial of `g` and apply Combinatorial Nullstellensatz.
  have hg_supp_ne : g.support.Nonempty := MvPolynomial.support_nonempty.mpr hg0
  obtain ⟨d₀, hd₀_mem, hd₀_max⟩ :=
    Finset.exists_max_image g.support (fun v : ι →₀ ℕ ↦ ∑ i : ι, v i) hg_supp_ne
  let d : ι → ℕ := fun i ↦ d₀ i
  have hd_eq : Finsupp.equivFunOnFinite.symm d = d₀ := Finsupp.ext fun _ ↦ rfl
  have hdeg : g.totalDegree ≤ ∑ i : ι, d i := by
    refine Finset.sup_le fun v hv ↦ ?_
    have hsum : (v.sum fun _ k ↦ k) = ∑ i : ι, v i := Finsupp.sum_fintype _ _ (fun _ ↦ rfl)
    rw [hsum]
    exact hd₀_max v hv
  have hcoeff : g.coeff (Finsupp.equivFunOnFinite.symm d) ≠ 0 := by
    rw [hd_eq]
    exact MvPolynomial.mem_support_iff.mp hd₀_mem
  let U : ι → Finset R := fun i ↦ (S i).map ⟨Units.val, Units.val_injective⟩
  have hU_card : ∀ i : ι, d i < (U i).card := by
    intro i
    rw [Finset.card_map]
    exact lt_of_le_of_lt (hg_supp_sub d₀ hd₀_mem i) (hS i)
  obtain ⟨α, hαU, hα_ne⟩ := MvPolynomial.exists_eval_ne_zero_of_coeff_ne_zero hdeg hcoeff hU_card
  have hpre : ∀ i : ι, ∃ u ∈ S i, (u : R) = α i := by
    intro i
    rcases Finset.mem_map.mp (hαU i) with ⟨u, hu, hu_eq⟩
    exact ⟨u, hu, hu_eq⟩
  choose x hxS hx_eq using hpre
  have hx_pi : x ∈ Fintype.piFinset S := Fintype.mem_piFinset.mpr hxS
  have hα_fun : (fun i ↦ (x i : R)) = α := funext hx_eq
  exact hα_ne (hα_fun ▸ hg_eval x hx_pi)

/-- If `P` is contained in the real box `[a, b]` and `Set.range p` contains a Cartesian grid
`Fintype.piFinset S` with `b i - a i < (S i).card`, then the evaluation map restricted to
`polytopePolySpace K P` has trivial kernel. -/
theorem ker_toricEvalLinearMap_domRestrict_eq_bot {K ι κ : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] {P : Set (ι → ℝ)} {p : κ → (ι → Kˣ)} {a b : ι → ℕ}
    (hP : P ⊆ {x : ι → ℝ | ∀ i, (a i : ℝ) ≤ x i ∧ x i ≤ (b i : ℝ)})
    {S : ι → Finset Kˣ} (hS : ∀ i, b i - a i < (S i).card)
    (hp : (Fintype.piFinset S : Set (ι → Kˣ)) ⊆ Set.range p) :
    LinearMap.ker ((toricEvalLinearMap K p).domRestrict (polytopePolySpace K P)) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro ⟨f, hfP⟩ hfker
  rw [LinearMap.mem_ker, LinearMap.domRestrict_apply] at hfker
  have hf_supp : ∀ u ∈ f.support, ∀ i, a i ≤ u i ∧ u i ≤ b i := by
    intro u hu i
    have hbox := hP (mem_polytopePolySpace_iff.mp hfP u hu) i
    exact ⟨Nat.cast_le.mp hbox.1, Nat.cast_le.mp hbox.2⟩
  have hf_eval : ∀ x ∈ Fintype.piFinset S, MvPolynomial.eval (fun i ↦ (x i : K)) f = 0 := by
    intro x hx
    rcases hp hx with ⟨j, rfl⟩
    exact congrFun hfker j
  ext1
  exact eq_zero_of_support_subset_box_of_eval_eq_zero hf_supp hS hf_eval

/-- Injectivity form of `ker_toricEvalLinearMap_domRestrict_eq_bot`. -/
theorem injective_toricEvalLinearMap_domRestrict {K ι κ : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] {P : Set (ι → ℝ)} {p : κ → (ι → Kˣ)} {a b : ι → ℕ}
    (hP : P ⊆ {x : ι → ℝ | ∀ i, (a i : ℝ) ≤ x i ∧ x i ≤ (b i : ℝ)})
    {S : ι → Finset Kˣ} (hS : ∀ i, b i - a i < (S i).card)
    (hp : (Fintype.piFinset S : Set (ι → Kˣ)) ⊆ Set.range p) :
    Function.Injective ((toricEvalLinearMap K p).domRestrict (polytopePolySpace K P)) :=
  LinearMap.ker_eq_bot.mp (ker_toricEvalLinearMap_domRestrict_eq_bot hP hS hp)

/-- Under the box-grid injectivity hypotheses, `toricEvalCode K P p` has the same `K`-dimension
as `polytopePolySpace K P`. -/
theorem finrank_toricEvalCode_eq_finrank_polytopePolySpace {K ι κ : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] {P : Set (ι → ℝ)} {p : κ → (ι → Kˣ)} {a b : ι → ℕ}
    (hP : P ⊆ {x : ι → ℝ | ∀ i, (a i : ℝ) ≤ x i ∧ x i ≤ (b i : ℝ)})
    {S : ι → Finset Kˣ} (hS : ∀ i, b i - a i < (S i).card)
    (hp : (Fintype.piFinset S : Set (ι → Kˣ)) ⊆ Set.range p) :
    Module.finrank K (toricEvalCode K P p) = Module.finrank K (polytopePolySpace K P) := by
  have hinj := injective_toricEvalLinearMap_domRestrict hP hS hp
  exact (LinearEquiv.ofInjective _ hinj).symm.finrank_eq

private lemma isBounded_box_real {ι : Type*} (a b : ι → ℕ) :
    Bornology.IsBounded {x : ι → ℝ | ∀ i, (a i : ℝ) ≤ x i ∧ x i ≤ (b i : ℝ)} := by
  have heq : {x : ι → ℝ | ∀ i, (a i : ℝ) ≤ x i ∧ x i ≤ (b i : ℝ)} =
      Set.pi Set.univ fun i ↦ Set.Icc (a i : ℝ) (b i : ℝ) := by
    ext x
    exact ⟨fun h i _ ↦ h i, fun h i ↦ h i trivial⟩
  rw [heq]
  exact Bornology.isBounded_pi.mpr (Or.inr fun i ↦ Metric.isBounded_Icc (a i : ℝ) (b i : ℝ))

/-- Under the box-grid injectivity hypotheses (with `P` bounded automatically via `[a, b]`), the
`K`-dimension of `toricEvalCode K P p` equals the number of exponent vectors casting into `P`. -/
theorem finrank_toricEvalCode_eq_ncard {K ι κ : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] {P : Set (ι → ℝ)} {p : κ → (ι → Kˣ)} {a b : ι → ℕ}
    (hP : P ⊆ {x : ι → ℝ | ∀ i, (a i : ℝ) ≤ x i ∧ x i ≤ (b i : ℝ)})
    {S : ι → Finset Kˣ} (hS : ∀ i, b i - a i < (S i).card)
    (hp : (Fintype.piFinset S : Set (ι → Kˣ)) ⊆ Set.range p) :
    Module.finrank K (toricEvalCode K P p) =
      Set.ncard {u : ι →₀ ℕ | MvPolynomial.exponentCast u ∈ P} := by
  rw [finrank_toricEvalCode_eq_finrank_polytopePolySpace hP hS hp,
    finrank_polytopePolySpace_eq_ncard ((isBounded_box_real a b).subset hP)]

/-- Under the box-grid injectivity hypotheses (with `a i ≥ 0`, hence `P` in the nonnegative
orthant), the `K`-dimension of `toricEvalCode K P p` equals `LatticePolytope.ehrCount P 1`. -/
theorem finrank_toricEvalCode_eq_ehrCount {K ι κ : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] {P : Set (ι → ℝ)} {p : κ → (ι → Kˣ)} {a b : ι → ℕ}
    (hP : P ⊆ {x : ι → ℝ | ∀ i, (a i : ℝ) ≤ x i ∧ x i ≤ (b i : ℝ)})
    {S : ι → Finset Kˣ} (hS : ∀ i, b i - a i < (S i).card)
    (hp : (Fintype.piFinset S : Set (ι → Kˣ)) ⊆ Set.range p) :
    Module.finrank K (toricEvalCode K P p) = LatticePolytope.ehrCount P 1 := by
  have hnonneg : P ⊆ {x : ι → ℝ | ∀ j, 0 ≤ x j} := fun x hx j ↦
    le_trans (Nat.cast_nonneg (a j)) (hP hx j).1
  rw [finrank_toricEvalCode_eq_finrank_polytopePolySpace hP hS hp,
    finrank_polytopePolySpace_eq_ehrCount ((isBounded_box_real a b).subset hP) hnonneg]

private lemma toricEvalLinearMap_ne_zero_of_ker_eq_bot {K ι κ : Type*} [CommSemiring K]
    {P : Set (ι → ℝ)} {p : κ → (ι → Kˣ)}
    (hker : LinearMap.ker ((toricEvalLinearMap K p).domRestrict (polytopePolySpace K P)) = ⊥)
    {f : MvPolynomial ι K} (hfP : f ∈ polytopePolySpace K P) (hf0 : f ≠ 0) :
    toricEvalLinearMap K p f ≠ 0 := by
  intro h0
  have hf_ker : (⟨f, hfP⟩ : polytopePolySpace K P) ∈
      LinearMap.ker ((toricEvalLinearMap K p).domRestrict (polytopePolySpace K P)) := h0
  rw [hker, Submodule.mem_bot, Subtype.mk.injEq] at hf_ker
  exact hf0 hf_ker

private lemma card_eval_roots_le {K ι κ : Type*} [CommSemiring K] [DecidableEq K] [Fintype κ]
    (p : κ → (ι → Kˣ)) (f : MvPolynomial ι K) :
    (Finset.univ.filter fun j : κ ↦ MvPolynomial.eval (fun i ↦ (p j i : K)) f = 0).card ≤
      Fintype.card κ :=
  (Finset.card_filter_le _ _).trans (by simp)

/-- When the restricted evaluation map has trivial kernel and `polytopePolySpace K P` contains a
nonzero polynomial, the toric evaluation code `toricEvalCode K P p` is nontrivial (`≠ ⊥`). -/
theorem toricEvalCode_ne_bot {K ι κ : Type*} [CommSemiring K]
    {P : Set (ι → ℝ)} {p : κ → (ι → Kˣ)}
    (hker : LinearMap.ker ((toricEvalLinearMap K p).domRestrict (polytopePolySpace K P)) = ⊥)
    (hne : ∃ f ∈ polytopePolySpace K P, f ≠ 0) :
    toricEvalCode K P p ≠ ⊥ := by
  rcases hne with ⟨f, hfP, hf0⟩
  intro hbot
  have hc_mem : toricEvalLinearMap K p f ∈ toricEvalCode K P p :=
    mem_toricEvalCode_iff.mpr ⟨f, hfP, fun _ ↦ rfl⟩
  rw [hbot, Submodule.mem_bot] at hc_mem
  exact toricEvalLinearMap_ne_zero_of_ker_eq_bot hker hfP hf0 hc_mem

/-- The Hamming weight of `toricEvalLinearMap K p f` equals `Fintype.card κ` minus the number of
evaluation points `j : κ` where `f` vanishes. -/
theorem hammingNorm_toricEvalLinearMap {K ι κ : Type*} [CommSemiring K] [DecidableEq K]
    [Fintype κ] (p : κ → (ι → Kˣ)) (f : MvPolynomial ι K) :
    hammingNorm (toricEvalLinearMap K p f) =
      Fintype.card κ -
        (Finset.univ.filter fun j : κ ↦ MvPolynomial.eval (fun i ↦ (p j i : K)) f = 0).card := by
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset κ))
    (p := fun j : κ ↦ MvPolynomial.eval (fun i ↦ (p j i : K)) f ≠ 0)
  simp only [Finset.card_univ, ne_eq, not_not] at hsum
  have hnorm : hammingNorm (toricEvalLinearMap K p f) =
      (Finset.univ.filter fun j : κ ↦ ¬ MvPolynomial.eval (fun i ↦ (p j i : K)) f = 0).card := by
    simp only [hammingNorm, toricEvalLinearMap_apply, ne_eq]
    congr! 1
  rw [← hnorm] at hsum
  exact Nat.eq_sub_of_add_eq hsum

/-- For any codeword `c = toricEvalLinearMap K p f` in `toricEvalCode K P p`, `hammingNorm c`
equals `Fintype.card κ` minus the number of evaluation points where `f` vanishes. -/
theorem hammingNorm_codeword_eq_card_sub_roots {K ι κ : Type*} [CommSemiring K] [DecidableEq K]
    [Fintype κ] {p : κ → (ι → Kˣ)} {f : MvPolynomial ι K} {c : κ → K}
    (hc : toricEvalLinearMap K p f = c) :
    hammingNorm c =
      Fintype.card κ -
        (Finset.univ.filter fun j : κ ↦ MvPolynomial.eval (fun i ↦ (p j i : K)) f = 0).card := by
  rw [← hc]
  exact hammingNorm_toricEvalLinearMap p f

/-- Characterization of a Hamming weight lower bound `d` on all nonzero codewords of
`toricEvalCode K P p` when the evaluation map is injective on `polytopePolySpace K P` and
`polytopePolySpace K P` contains a nonzero polynomial. -/
theorem le_hammingNorm_toricEvalCode_iff {K ι κ : Type*} [CommSemiring K] [DecidableEq K]
    [Fintype κ] {P : Set (ι → ℝ)} {p : κ → (ι → Kˣ)}
    (hker : LinearMap.ker ((toricEvalLinearMap K p).domRestrict (polytopePolySpace K P)) = ⊥)
    (hne : ∃ f ∈ polytopePolySpace K P, f ≠ 0) (d : ℕ) :
    (∀ c ∈ toricEvalCode K P p, c ≠ 0 → d ≤ hammingNorm c) ↔
      d ≤ Fintype.card κ ∧
        ∀ f ∈ polytopePolySpace K P, f ≠ 0 →
          (Finset.univ.filter fun j : κ ↦ MvPolynomial.eval (fun i ↦ (p j i : K)) f = 0).card ≤
            Fintype.card κ - d := by
  refine ⟨fun hd ↦ ?_, fun ⟨_, hroots⟩ c hc hc0 ↦ ?_⟩
  · obtain ⟨f₀, hf₀P, hf₀0⟩ := hne
    have hc₀_mem : toricEvalLinearMap K p f₀ ∈ toricEvalCode K P p :=
      mem_toricEvalCode_iff.mpr ⟨f₀, hf₀P, fun _ ↦ rfl⟩
    have hc₀_ne : toricEvalLinearMap K p f₀ ≠ 0 :=
      toricEvalLinearMap_ne_zero_of_ker_eq_bot hker hf₀P hf₀0
    have hd_le : d ≤ Fintype.card κ :=
      (hd _ hc₀_mem hc₀_ne).trans hammingNorm_le_card_fintype
    refine ⟨hd_le, fun f hfP hf0 ↦ ?_⟩
    have hc_mem : toricEvalLinearMap K p f ∈ toricEvalCode K P p :=
      mem_toricEvalCode_iff.mpr ⟨f, hfP, fun _ ↦ rfl⟩
    have hc_ne : toricEvalLinearMap K p f ≠ 0 :=
      toricEvalLinearMap_ne_zero_of_ker_eq_bot hker hfP hf0
    have hwt := hd _ hc_mem hc_ne
    rw [hammingNorm_toricEvalLinearMap] at hwt
    have hcard_le := card_eval_roots_le p f
    omega
  · rcases mem_toricEvalCode_iff.mp hc with ⟨f, hfP, hfc⟩
    have hfc_eq : toricEvalLinearMap K p f = c := funext hfc
    have hf0 : f ≠ 0 := by
      rintro rfl
      rw [map_zero] at hfc_eq
      exact hc0 hfc_eq.symm
    have hr := hroots f hfP hf0
    have hcard_le := card_eval_roots_le p f
    rw [hammingNorm_codeword_eq_card_sub_roots hfc_eq]
    omega

/-- Simplified Hamming weight lower bound equivalence when `d ≤ Fintype.card κ`. -/
theorem le_hammingNorm_toricEvalCode_iff_of_le {K ι κ : Type*} [CommSemiring K] [DecidableEq K]
    [Fintype κ] {P : Set (ι → ℝ)} {p : κ → (ι → Kˣ)}
    (hker : LinearMap.ker ((toricEvalLinearMap K p).domRestrict (polytopePolySpace K P)) = ⊥)
    (hne : ∃ f ∈ polytopePolySpace K P, f ≠ 0) {d : ℕ} (hd : d ≤ Fintype.card κ) :
    (∀ c ∈ toricEvalCode K P p, c ≠ 0 → d ≤ hammingNorm c) ↔
      ∀ f ∈ polytopePolySpace K P, f ≠ 0 →
        (Finset.univ.filter fun j : κ ↦ MvPolynomial.eval (fun i ↦ (p j i : K)) f = 0).card ≤
          Fintype.card κ - d := by
  rw [le_hammingNorm_toricEvalCode_iff hker hne d]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hd, h⟩⟩

/-- Characterization of minimum Hamming distance bounds
`d ≤ Set.hammingMinDist (toricEvalCode K P p)` via maximum root counts on the evaluation set `p`.
-/
theorem le_hammingMinDist_toricEvalCode_iff {K ι κ : Type*} [CommRing K] [DecidableEq K]
    [Fintype κ] {P : Set (ι → ℝ)} {p : κ → (ι → Kˣ)}
    (hker : LinearMap.ker ((toricEvalLinearMap K p).domRestrict (polytopePolySpace K P)) = ⊥)
    (hne : ∃ f ∈ polytopePolySpace K P, f ≠ 0) (d : ℕ) :
    d ≤ Set.hammingMinDist (toricEvalCode K P p : Set (κ → K)) ↔
      d ≤ Fintype.card κ ∧
        ∀ f ∈ polytopePolySpace K P, f ≠ 0 →
          (Finset.univ.filter fun j : κ ↦ MvPolynomial.eval (fun i ↦ (p j i : K)) f = 0).card ≤
            Fintype.card κ - d := by
  have hadd : (toricEvalCode K P p).toAddSubgroup ≠ ⊥ := by
    intro hbot
    apply toricEvalCode_ne_bot hker hne
    ext x
    exact AddSubgroup.ext_iff.mp hbot x
  change d ≤ Set.hammingMinDist ((toricEvalCode K P p).toAddSubgroup : Set (κ → K)) ↔ _
  rw [Set.le_hammingMinDist_iff_hammingNorm hadd]
  simp only [Submodule.mem_toAddSubgroup]
  exact le_hammingNorm_toricEvalCode_iff hker hne d

/-- Simplified minimum Hamming distance bound equivalence when `d ≤ Fintype.card κ`. -/
theorem le_hammingMinDist_toricEvalCode_iff_of_le {K ι κ : Type*} [CommRing K] [DecidableEq K]
    [Fintype κ] {P : Set (ι → ℝ)} {p : κ → (ι → Kˣ)}
    (hker : LinearMap.ker ((toricEvalLinearMap K p).domRestrict (polytopePolySpace K P)) = ⊥)
    (hne : ∃ f ∈ polytopePolySpace K P, f ≠ 0) {d : ℕ} (hd : d ≤ Fintype.card κ) :
    d ≤ Set.hammingMinDist (toricEvalCode K P p : Set (κ → K)) ↔
      ∀ f ∈ polytopePolySpace K P, f ≠ 0 →
        (Finset.univ.filter fun j : κ ↦ MvPolynomial.eval (fun i ↦ (p j i : K)) f = 0).card ≤
          Fintype.card κ - d := by
  rw [le_hammingMinDist_toricEvalCode_iff hker hne d]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hd, h⟩⟩

/-- Exact formula for the minimum Hamming distance of a nontrivial injective toric evaluation
code `toricEvalCode K P p` in terms of the supremum root count over nonzero polynomials in
`polytopePolySpace K P`. -/
theorem hammingMinDist_toricEvalCode_eq {K ι κ : Type*} [CommRing K] [DecidableEq K]
    [Fintype κ] {P : Set (ι → ℝ)} {p : κ → (ι → Kˣ)}
    (hker : LinearMap.ker ((toricEvalLinearMap K p).domRestrict (polytopePolySpace K P)) = ⊥)
    (hne : ∃ f ∈ polytopePolySpace K P, f ≠ 0) :
    Set.hammingMinDist (toricEvalCode K P p : Set (κ → K)) =
      Fintype.card κ -
        sSup {(Finset.univ.filter fun j : κ ↦ MvPolynomial.eval (fun i ↦ (p j i : K)) f = 0).card |
          (f : MvPolynomial ι K) (_ : f ∈ polytopePolySpace K P) (_ : f ≠ 0)} := by
  let S : Set ℕ :=
    {(Finset.univ.filter fun j : κ ↦ MvPolynomial.eval (fun i ↦ (p j i : K)) f = 0).card |
      (f : MvPolynomial ι K) (_ : f ∈ polytopePolySpace K P) (_ : f ≠ 0)}
  change Set.hammingMinDist (toricEvalCode K P p : Set (κ → K)) = Fintype.card κ - sSup S
  have hS_ne : S.Nonempty := by
    rcases hne with ⟨f, hfP, hf0⟩
    exact ⟨_, ⟨f, hfP, hf0, rfl⟩⟩
  have hS_bdd : BddAbove S := by
    refine ⟨Fintype.card κ, ?_⟩
    rintro _ ⟨f, _, _, rfl⟩
    exact card_eval_roots_le p f
  have hsup_le : sSup S ≤ Fintype.card κ := by
    refine csSup_le hS_ne ?_
    rintro _ ⟨f, _, _, rfl⟩
    exact card_eval_roots_le p f
  refine Nat.le_antisymm ?_ ?_
  · have hmin_le : Set.hammingMinDist (toricEvalCode K P p : Set (κ → K)) ≤ Fintype.card κ :=
      Set.hammingMinDist_le_card
    have hall := ((le_hammingMinDist_toricEvalCode_iff hker hne _).mp le_rfl).2
    have hsup_bound : sSup S ≤
        Fintype.card κ - Set.hammingMinDist (toricEvalCode K P p : Set (κ → K)) := by
      refine csSup_le hS_ne ?_
      rintro _ ⟨f, hfP, hf0, rfl⟩
      exact hall f hfP hf0
    omega
  · refine (le_hammingMinDist_toricEvalCode_iff hker hne _).mpr ⟨Nat.sub_le _ _, ?_⟩
    intro f hfP hf0
    have hmem : (Finset.univ.filter fun j : κ ↦
        MvPolynomial.eval (fun i ↦ (p j i : K)) f = 0).card ∈ S := ⟨f, hfP, hf0, rfl⟩
    have hle := le_csSup hS_bdd hmem
    omega

end BoxInjectivityAndDistance

/-! ### Explicit toric code and sharpness witnesses -/

section Witnesses

private lemma rat_linear_mem_unitInterval (c : ℚ) :
    MvPolynomial.X (0 : Fin 1) - MvPolynomial.C c ∈
      polytopePolySpace ℚ {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1} := by
  rw [mem_polytopePolySpace_iff]
  intro u hu
  rcases Finset.mem_union.mp (Finsupp.support_sub hu) with hX | hc
  · have hu_eq : u = Finsupp.single 0 1 :=
      Finset.mem_singleton.mp (MvPolynomial.support_X (R := ℚ) ▸ hX)
    simp [hu_eq]
  · rw [MvPolynomial.C_apply] at hc
    have hu_eq : u = 0 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hc)
    simp [hu_eq]

private lemma rat_quadratic_mem_interval :
    (MvPolynomial.X (0 : Fin 1) - 1) * (MvPolynomial.X 0 - 2) ∈
      polytopePolySpace ℚ {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 2} := by
  have h1 : MvPolynomial.X (0 : Fin 1) - (1 : MvPolynomial (Fin 1) ℚ) ∈
      polytopePolySpace ℚ {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1} := by
    simpa using rat_linear_mem_unitInterval 1
  have h2 : MvPolynomial.X (0 : Fin 1) - (2 : MvPolynomial (Fin 1) ℚ) ∈
      polytopePolySpace ℚ {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1} := by
    simpa [map_ofNat] using rat_linear_mem_unitInterval 2
  refine polytopePolySpace_mono ?_ (mul_mem_polytopePolySpace_add h1 h2)
  rintro x ⟨y, hy, z, hz, rfl⟩
  simp only [Set.mem_ofPred_eq, Pi.add_apply] at hy hz ⊢
  constructor <;> linarith

private lemma rat_unitInterval_poly_roots_le_one {f : MvPolynomial (Fin 1) ℚ}
    (hfP : f ∈ polytopePolySpace ℚ {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1})
    (hf0 : f ≠ 0) {κ : Type*} [Fintype κ]
    (q : κ → ℚˣ) (hq : Function.Injective q) :
    (Finset.univ.filter fun j : κ ↦ MvPolynomial.eval (fun _ ↦ (q j : ℚ)) f = 0).card ≤ 1 := by
  classical
  have hsupp := mem_polytopePolySpace_iff.mp hfP
  have hdeg_le : ∀ u ∈ f.support, u 0 ≤ 1 := by
    intro u hu
    have h1 := (hsupp u hu).2
    simp only [MvPolynomial.exponentCast_apply] at h1
    exact_mod_cast h1
  have hsub : f.support ⊆ {0, Finsupp.single 0 1} := by
    intro u hu
    have hu0 := hdeg_le u hu
    have hu_eq : u = Finsupp.single 0 (u 0) := Finsupp.ext fun i ↦ by fin_cases i; simp
    rw [hu_eq]
    interval_cases (u 0) <;> simp
  have hf_expand : ∀ x : ℚ,
      MvPolynomial.eval (fun _ ↦ x) f = f.coeff 0 + f.coeff (Finsupp.single 0 1) * x := by
    intro x
    rw [f.as_sum, map_sum, Finset.sum_subset hsub (fun u _ hnu ↦ by
      simp [MvPolynomial.notMem_support_iff.mp hnu])]
    have h01 : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 1 := by
      intro h; have h0 := DFunLike.congr_fun h 0; simp at h0
    simp [Finset.sum_insert, h01, MvPolynomial.eval_monomial]
  rw [Finset.card_le_one]
  intro j₁ hj₁ j₂ hj₂
  by_contra hne
  have hev₁ : f.coeff 0 + f.coeff (Finsupp.single 0 1) * (q j₁ : ℚ) = 0 := by
    simpa [hf_expand] using (Finset.mem_filter.mp hj₁).2
  have hev₂ : f.coeff 0 + f.coeff (Finsupp.single 0 1) * (q j₂ : ℚ) = 0 := by
    simpa [hf_expand] using (Finset.mem_filter.mp hj₂).2
  have hx₁₂ : (q j₁ : ℚ) - (q j₂ : ℚ) ≠ 0 :=
    sub_ne_zero.mpr (Units.val_injective.ne (hq.ne hne))
  have hc₁_eq : f.coeff (Finsupp.single 0 1) * ((q j₁ : ℚ) - (q j₂ : ℚ)) = 0 := by
    linear_combination hev₁ - hev₂
  have hc₁ : f.coeff (Finsupp.single 0 1) = 0 := (mul_eq_zero.mp hc₁_eq).resolve_right hx₁₂
  have hc₀ : f.coeff 0 = 0 := by linear_combination hev₁ - (q j₁ : ℚ) * hc₁
  apply hf0
  rw [f.as_sum]
  refine Finset.sum_eq_zero fun u hu ↦ ?_
  rcases Finset.mem_insert.mp (hsub hu) with rfl | h1
  · simp [hc₀]
  · rw [Finset.mem_singleton.mp h1]; simp [hc₁]

/-- **Positive Reed–Solomon Toric Code Witness**: evaluating polynomials supported in the unit
interval `P = [0, 1] ⊆ ℝ^1` at `{1, 2, 3} ⊆ ℚˣ` produces a `[3, 2, 2]_ℚ` MDS toric evaluation
code with trivial evaluation kernel, dimension `2 = ehrCount P 1`, and minimum Hamming distance `2`.
-/
theorem reedSolomonToricCode_rat_witness :
    let P : Set (Fin 1 → ℝ) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1}
    let q : Fin 3 → ℚˣ := ![
      Units.mk0 1 (by norm_num),
      Units.mk0 2 (by norm_num),
      Units.mk0 3 (by norm_num)]
    let p : Fin 3 → (Fin 1 → ℚˣ) := fun j _ ↦ q j
    LinearMap.ker ((toricEvalLinearMap ℚ p).domRestrict (polytopePolySpace ℚ P)) = ⊥ ∧
      Module.finrank ℚ (toricEvalCode ℚ P p) = 2 ∧
      LatticePolytope.ehrCount P 1 = 2 ∧
      Set.hammingMinDist (toricEvalCode ℚ P p : Set (Fin 3 → ℚ)) = 2 := by
  intro P q p
  let a : Fin 1 → ℕ := fun _ ↦ 0
  let b : Fin 1 → ℕ := fun _ ↦ 1
  let S : Fin 1 → Finset ℚˣ := fun _ ↦ Finset.univ.image q
  have hq_inj : Function.Injective q := by
    intro i j hij
    have hval := congrArg Units.val hij
    fin_cases i <;> fin_cases j <;> simp [q] at hval ⊢
  have hS_card : ∀ i : Fin 1, b i - a i < (S i).card := by
    intro i
    fin_cases i
    simp [a, b, S, Finset.card_image_of_injective _ hq_inj]
  have hP_box : P ⊆ {x : Fin 1 → ℝ | ∀ i, (a i : ℝ) ≤ x i ∧ x i ≤ (b i : ℝ)} := by
    intro x hx i
    fin_cases i
    dsimp only [P, a, b] at hx ⊢
    norm_num
    exact hx
  have hp_range : (Fintype.piFinset S : Set (Fin 1 → ℚˣ)) ⊆ Set.range p := by
    intro x hx
    have hx0 : x 0 ∈ S 0 := Fintype.mem_piFinset.mp hx 0
    rcases Finset.mem_image.mp hx0 with ⟨j, _, hj⟩
    refine ⟨j, funext fun i ↦ ?_⟩
    fin_cases i
    exact hj
  have hker :
      LinearMap.ker ((toricEvalLinearMap ℚ p).domRestrict (polytopePolySpace ℚ P)) = ⊥ :=
    ker_toricEvalLinearMap_domRestrict_eq_bot hP_box hS_card hp_range
  have hehr : LatticePolytope.ehrCount P 1 = 2 := by
    have hlat : LatticePolytope.latticeSet P 1 = {fun _ ↦ (0 : ℤ), fun _ ↦ (1 : ℤ)} := by
      ext z
      simp only [LatticePolytope.mem_latticeSet, Nat.cast_one, one_smul, Set.mem_ofPred_eq, P,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h0, h1⟩
        have hz0 : (0 : ℤ) ≤ z 0 := Int.cast_nonneg_iff.mp h0
        have hz1 : z 0 ≤ (1 : ℤ) := by exact_mod_cast h1
        interval_cases hval : z 0
        · left; ext i; fin_cases i; exact hval
        · right; ext i; fin_cases i; exact hval
      · rintro (rfl | rfl) <;> norm_num
    rw [LatticePolytope.ehrCount_def, hlat, Set.ncard_insert_of_notMem, Set.ncard_singleton]
    simp only [Set.mem_singleton_iff]
    intro h
    have h0 := congrFun h 0
    norm_num at h0
  have hdim : Module.finrank ℚ (toricEvalCode ℚ P p) = 2 := by
    rw [finrank_toricEvalCode_eq_ehrCount hP_box hS_card hp_range, hehr]
  let f₀ : MvPolynomial (Fin 1) ℚ := MvPolynomial.X 0 - 1
  have hf₀_mem : f₀ ∈ polytopePolySpace ℚ P := by
    simpa [f₀, P] using rat_linear_mem_unitInterval 1
  have hf₀_ne : f₀ ≠ 0 := by
    intro h0
    have hev2 := congrArg (MvPolynomial.eval (fun _ : Fin 1 ↦ (2 : ℚ))) h0
    simp [f₀] at hev2
    norm_num at hev2
  have hne : ∃ f ∈ polytopePolySpace ℚ P, f ≠ 0 := ⟨f₀, hf₀_mem, hf₀_ne⟩
  have hf₀_roots :
      (Finset.univ.filter fun j : Fin 3 ↦ MvPolynomial.eval (fun _ ↦ (q j : ℚ)) f₀ = 0).card =
        1 := by
    have hset :
        (Finset.univ.filter fun j : Fin 3 ↦ MvPolynomial.eval (fun _ ↦ (q j : ℚ)) f₀ = 0) =
        {0} := by
      ext j
      fin_cases j <;> simp [f₀, q, map_sub] <;> norm_num
    rw [hset, Finset.card_singleton]
  have hdist : Set.hammingMinDist (toricEvalCode ℚ P p : Set (Fin 3 → ℚ)) = 2 := by
    refine le_antisymm ?_ ?_
    · have hd_le : Set.hammingMinDist (toricEvalCode ℚ P p : Set (Fin 3 → ℚ)) ≤
          Fintype.card (Fin 3) := Set.hammingMinDist_le_card
      have hall := ((le_hammingMinDist_toricEvalCode_iff hker hne _).mp le_rfl).2 f₀ hf₀_mem hf₀_ne
      rw [hf₀_roots] at hall
      simp only [Fintype.card_fin] at hd_le hall
      omega
    · refine (le_hammingMinDist_toricEvalCode_iff_of_le hker hne (by simp)).mpr ?_
      intro f hfP hf0
      have hle1 := rat_unitInterval_poly_roots_le_one hfP hf0 q hq_inj
      simp only [Fintype.card_fin]
      omega
  exact ⟨hker, hdim, hehr, hdist⟩

/-- **Box-Cardinality Sharpness Witness**: for `P = [0, 2] ⊆ ℝ^1` (`b 0 - a 0 = 2`), choosing a
two-point grid `S 0 = {1, 2} ⊆ ℚˣ` with `(S 0).card = 2 = b 0 - a 0` allows the nonzero polynomial
`f = (X 0 - 1) * (X 0 - 2) ∈ polytopePolySpace ℚ P` to vanish identically on `Fintype.piFinset S`.
-/
theorem boxCard_sharpness_rat_witness :
    let P : Set (Fin 1 → ℝ) := {x | 0 ≤ x 0 ∧ x 0 ≤ 2}
    let S : Fin 1 → Finset ℚˣ :=
      fun _ ↦ {Units.mk0 1 (by norm_num), Units.mk0 2 (by norm_num)}
    let f : MvPolynomial (Fin 1) ℚ := (MvPolynomial.X 0 - 1) * (MvPolynomial.X 0 - 2)
    (S 0).card = 2 ∧
      f ∈ polytopePolySpace ℚ P ∧
      f ≠ 0 ∧
      ∀ x ∈ Fintype.piFinset S, MvPolynomial.eval (fun i ↦ (x i : ℚ)) f = 0 := by
  intro P S f
  refine ⟨?_, rat_quadratic_mem_interval, ?_, ?_⟩
  · simp only [S]
    rw [Finset.card_pair]
    intro h
    have hval := congrArg Units.val h
    norm_num at hval
  · intro h0
    have hev3 := congrArg (MvPolynomial.eval (fun _ : Fin 1 ↦ (3 : ℚ))) h0
    simp [f] at hev3
    norm_num at hev3
  · intro x hx
    have hx0 : x 0 ∈ S 0 := Fintype.mem_piFinset.mp hx 0
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx0
    simp only [f, map_mul, map_sub, MvPolynomial.eval_X, map_one, map_ofNat, mul_eq_zero,
      sub_eq_zero]
    rcases hx0 with h1 | h2
    · left; exact congrArg Units.val h1
    · right; exact congrArg Units.val h2

end Witnesses

end CodingTheory
