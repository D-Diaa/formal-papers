module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.Finite.Polynomial
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/-!
# The Croot–Lev–Pach Polynomial Method over Finite Fields

This module develops domain-agnostic algebraic and linear-algebraic infrastructure for the
polynomial method over finite fields, proved under standard Lean axioms:

1. **Point-Evaluation Duality (`PaperLib.MvPolynomial.restrictDegreeEvalEquiv`)**: Over any finite
   field `K` and finite coordinate index type `σ`, point evaluation identifies the reduced
   multivariate polynomial space `MvPolynomial.restrictDegree σ K (Fintype.card K - 1)` with the
   full function space `(σ → K) → K`, with explicit Lagrange inverse
   `f ↦ ∑ᶠ a, f a • MvPolynomial.indicator a`.
2. **Real-Threshold Total-Degree Filtration (`PaperLib.MvPolynomial.restrictReducedTotalDegree`,
   `PaperLib.MvPolynomial.reducedMonomialCount`)**: For any `d : ℝ`, the submodule spanned by
   reduced monomials of total degree at most `d`, its canonical monomial basis, dimension formula,
   intersection characterization with `MvPolynomial.restrictTotalDegree`, and complement symmetry
   under the degree-reversing involution `s i ↦ (Fintype.card K - 1) - s i`.
3. **Maximal-Support Dimension Bound (`PaperLib.Submodule.exists_mem_finrank_le_natCard_support`)**:
   Over any field `K` and finite set `X`, every linear subspace `V ≤ (X → K)` contains an element
   whose nonzero locus has cardinality at least `Module.finrank K V`.

## Main definitions

* `PaperLib.MvPolynomial.restrictDegreeEvalEquiv`: point-evaluation `LinearEquiv` on reduced
  multivariate polynomials over a finite field.
* `PaperLib.MvPolynomial.reducedExponents`, `PaperLib.MvPolynomial.reducedExponentsLE`,
  `PaperLib.MvPolynomial.reducedMonomialsLE`, `PaperLib.MvPolynomial.restrictReducedTotalDegree`,
  `PaperLib.MvPolynomial.restrictReducedTotalDegreeBasis`,
  `PaperLib.MvPolynomial.reducedMonomialCount`: real-threshold reduced bounded-total-degree
  filtration, canonical monomial basis, and monomial counts.
* `PaperLib.MvPolynomial.complementReducedExponent`: degree-reversing involution on reduced
  exponent multi-indices.

## Main results

* `PaperLib.MvPolynomial.restrictDegreeEvalEquiv_apply`,
  `PaperLib.MvPolynomial.restrictDegreeEvalEquiv_symm_coe`,
  `PaperLib.MvPolynomial.finrank_restrictDegree_card_sub_one`: explicit evaluation, Lagrange
  interpolation inverse, and dimension identity for reduced polynomials.
* `PaperLib.MvPolynomial.finrank_restrictReducedTotalDegree`,
  `PaperLib.MvPolynomial.restrictReducedTotalDegree_eq_inf`,
  `PaperLib.MvPolynomial.pow_card_le_reducedMonomialCount_add_sub`,
  `PaperLib.MvPolynomial.pow_card_sub_reducedMonomialCount_le`: dimension identity, intersection
  formula, and degree-reversal complement bounds.
* `PaperLib.Submodule.exists_mem_finrank_le_natCard_support`: maximal-support existence theorem for
  function subspaces over arbitrary fields.

## References

* Terence Tao and Van H. Vu, *Additive Combinatorics*, Cambridge University Press, 2006.
  DOI: `10.1017/cbo9780511755149`.
* Jacobus H. van Lint and Richard M. Wilson, *A Course in Combinatorics*, 2nd ed., Cambridge
  University Press, 2001. DOI: `10.1017/cbo9780511987045`.
* Roy Meshulam, *On subsets of finite abelian groups with no 3-term arithmetic progressions*,
  Journal of Combinatorial Theory, Series A **71** (1995), no. 1, 168–172.
  DOI: `10.1016/0097-3165(95)90024-1`.
* Yves Edel, *Extensions of generalized product caps*, Designs, Codes and Cryptography **31**
  (2004), no. 1, 5–14. DOI: `10.1023/a:1027365901231`.
* Michael Bateman and Nets Hawk Katz, *New bounds on cap sets*, Journal of the American
  Mathematical Society **25** (2012), no. 2, 585–613.
  DOI: `10.1090/s0894-0347-2011-00725-x`.
* Eric Naslund, *The partition rank of a tensor and k-right corners in F_q^n*, Journal of
  Combinatorial Theory, Series A **174** (2020), 105190.
  DOI: `10.1016/j.jcta.2019.105190`.
-/

public section

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

/-! ### 1. Point-Evaluation Linear Isomorphism on Reduced Polynomials -/

section PointEvalEquiv

/-- Over a finite field `K` and finite coordinate index type `σ`, point evaluation induces a
`K`-linear equivalence from the reduced multivariate polynomial space
`MvPolynomial.restrictDegree σ K (Fintype.card K - 1)` onto the function space `(σ → K) → K`, with
explicit inverse `f ↦ ∑ᶠ a, f a • MvPolynomial.indicator a`. -/
noncomputable def restrictDegreeEvalEquiv (σ K : Type*) [Field K] [Fintype K] [Fintype σ] :
    restrictDegree σ K (Fintype.card K - 1) ≃ₗ[K] ((σ → K) → K) where
  toFun p a := eval a p.1
  map_add' p q := by ext a; simp
  map_smul' c p := by ext a; simp
  invFun f :=
    ⟨∑ᶠ a : σ → K, f a • indicator a, by
      classical
      rw [finsum_eq_sum_of_fintype]
      exact Submodule.sum_mem _ fun a _ ↦
        Submodule.smul_mem _ _ (indicator_mem_restrictDegree a)⟩
  left_inv p := by
    classical
    apply Subtype.ext
    dsimp only
    rw [finsum_eq_sum_of_fintype]
    let evMap : restrictDegree σ K (Fintype.card K - 1) →ₗ[K] ((σ → K) → K) :=
      (evalₗ K σ).comp (restrictDegree σ K (Fintype.card K - 1)).subtype
    let interpMap : ((σ → K) → K) →ₗ[K] restrictDegree σ K (Fintype.card K - 1) :=
      { toFun := fun f ↦
          ⟨∑ a : σ → K, f a • indicator a,
            Submodule.sum_mem _ fun a _ ↦
              Submodule.smul_mem _ _ (indicator_mem_restrictDegree a)⟩
        map_add' := fun f g ↦ by
          apply Subtype.ext
          simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun c f ↦ by
          apply Subtype.ext
          simp [Finset.smul_sum, smul_smul] }
    have hright : ∀ f : (σ → K) → K, evMap (interpMap f) = f := by
      intro f
      ext b
      change eval b (∑ a : σ → K, f a • indicator a) = f b
      rw [eval_sum, Finset.sum_eq_single b]
      · rw [smul_eval, eval_indicator_apply_eq_one, mul_one]
      · intro a _ hab
        rw [smul_eval, eval_indicator_apply_eq_zero b a hab.symm, mul_zero]
      · intro hb; exact (hb (Finset.mem_univ b)).elim
    have hsurj : Function.Surjective evMap := fun f ↦ ⟨interpMap f, hright f⟩
    have hfin_dom :
        Module.finrank K (restrictDegree σ K (Fintype.card K - 1)) =
          Module.finrank K ((σ → K) → K) := by
      let S : Set (σ →₀ ℕ) := {s : σ →₀ ℕ | ∀ i : σ, s i ≤ Fintype.card K - 1}
      have : Finite S :=
        ((Set.Finite.pi' fun _ : σ ↦ Set.finite_le_nat (Fintype.card K - 1)).preimage
          DFunLike.coe_injective.injOn).to_subtype
      have hpos : 0 < Fintype.card K := Fintype.card_pos
      let e : S ≃ (σ → Fin (Fintype.card K)) :=
        { toFun := fun s i ↦ ⟨s.1 i, Nat.lt_of_le_pred hpos (s.2 i)⟩
          invFun := fun f ↦
            ⟨Finsupp.equivFunOnFinite.symm fun i ↦ (f i).1, fun i ↦ by
              change (f i).1 ≤ Fintype.card K - 1
              exact Nat.le_sub_one_of_lt (f i).2⟩
          left_inv := fun s ↦ by ext i; simp
          right_inv := fun f ↦ by ext i; simp }
      rw [show restrictDegree σ K (Fintype.card K - 1) = restrictSupport K S from rfl,
        Module.finrank_eq_nat_card_basis (basisRestrictSupport K S),
        Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
        Module.finrank_fintype_fun_eq_card, Fintype.card_fun]
    have hinj : Function.Injective evMap := by
      rw [← LinearMap.ker_eq_bot]
      exact (LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank hfin_dom).mpr
        (LinearMap.range_eq_top.mpr hsurj)
    have heq : interpMap (evMap p) = p := hinj (hright (evMap p))
    exact congrArg Subtype.val heq
  right_inv f := by
    classical
    ext b
    dsimp only
    rw [finsum_eq_sum_of_fintype, eval_sum, Finset.sum_eq_single b]
    · rw [smul_eval, eval_indicator_apply_eq_one, mul_one]
    · intro a _ hab
      rw [smul_eval, eval_indicator_apply_eq_zero b a hab.symm, mul_zero]
    · intro hb; exact (hb (Finset.mem_univ b)).elim

@[simp, grind =]
theorem restrictDegreeEvalEquiv_apply (σ K : Type*) [Field K] [Fintype K] [Fintype σ]
    (p : restrictDegree σ K (Fintype.card K - 1)) (a : σ → K) :
    restrictDegreeEvalEquiv σ K p a = eval a p.1 := by
  rfl

@[simp, grind =]
theorem restrictDegreeEvalEquiv_symm_coe (σ K : Type*) [Field K] [Fintype K] [Fintype σ]
    (f : (σ → K) → K) :
    ((restrictDegreeEvalEquiv σ K).symm f : MvPolynomial σ K) =
      ∑ᶠ a : σ → K, f a • indicator a := by
  rfl

/-- The reduced multivariate polynomial space over a finite field `K` in variables indexed by `σ`
has `K`-dimension `Fintype.card K ^ Fintype.card σ`. -/
theorem finrank_restrictDegree_card_sub_one (σ K : Type*) [Field K] [Fintype K] [Fintype σ] :
    Module.finrank K (restrictDegree σ K (Fintype.card K - 1)) =
      Fintype.card K ^ Fintype.card σ := by
  classical
  rw [(restrictDegreeEvalEquiv σ K).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fun]

end PointEvalEquiv

/-! ### 2. Real-Threshold Total-Degree Filtration and Complement Duality -/

section Filtration

/-- Set of reduced (`q`-power-free) exponent multi-indices `s : σ →₀ ℕ` satisfying
`s i ≤ Fintype.card K - 1` for every coordinate `i : σ`. -/
def reducedExponents (σ K : Type*) [Fintype K] : Set (σ →₀ ℕ) :=
  {s : σ →₀ ℕ | ∀ i : σ, s i ≤ Fintype.card K - 1}

@[grind =]
theorem mem_reducedExponents {σ K : Type*} [Fintype K] {s : σ →₀ ℕ} :
    s ∈ reducedExponents σ K ↔ ∀ i : σ, s i ≤ Fintype.card K - 1 :=
  Iff.rfl

/-- Set of reduced (`q`-power-free) exponent multi-indices `s : σ →₀ ℕ` of total degree
`(s.degree : ℝ) ≤ d`. -/
def reducedExponentsLE (σ K : Type*) [Fintype K] (d : ℝ) : Set (σ →₀ ℕ) :=
  {s : σ →₀ ℕ | (∀ i : σ, s i ≤ Fintype.card K - 1) ∧ (s.degree : ℝ) ≤ d}

@[grind =]
theorem mem_reducedExponentsLE {σ K : Type*} [Fintype K] {d : ℝ} {s : σ →₀ ℕ} :
    s ∈ reducedExponentsLE σ K d ↔
      (∀ i : σ, s i ≤ Fintype.card K - 1) ∧ (s.degree : ℝ) ≤ d :=
  Iff.rfl

theorem reducedExponentsLE_subset_reducedExponents (σ K : Type*) [Fintype K] (d : ℝ) :
    reducedExponentsLE σ K d ⊆ reducedExponents σ K :=
  fun _ hs ↦ hs.1

@[gcongr]
theorem reducedExponentsLE_mono {σ K : Type*} [Fintype K] {d₁ d₂ : ℝ} (h : d₁ ≤ d₂) :
    reducedExponentsLE σ K d₁ ⊆ reducedExponentsLE σ K d₂ :=
  fun _ hs ↦ ⟨hs.1, hs.2.trans h⟩

@[simp]
theorem reducedExponentsLE_of_neg (σ K : Type*) [Fintype K] {d : ℝ} (hd : d < 0) :
    reducedExponentsLE σ K d = ∅ := by
  ext s
  simp only [mem_reducedExponentsLE, Set.mem_empty_iff_false, iff_false, not_and]
  intro _
  linarith [Nat.cast_nonneg (α := ℝ) s.degree]

theorem zero_mem_reducedExponentsLE (σ K : Type*) [Fintype K] (d : ℝ) :
    (0 : σ →₀ ℕ) ∈ reducedExponentsLE σ K d ↔ 0 ≤ d := by
  simp [mem_reducedExponentsLE]

/-- Set of reduced basis monomials `monomial s 1` in `MvPolynomial σ K` of total degree at most
`d`. -/
noncomputable def reducedMonomialsLE (σ K : Type*) [CommSemiring K] [Fintype K] (d : ℝ) :
    Set (MvPolynomial σ K) :=
  (fun s : σ →₀ ℕ ↦ monomial s (1 : K)) '' reducedExponentsLE σ K d

@[grind =]
theorem mem_reducedMonomialsLE {σ K : Type*} [CommSemiring K] [Fintype K] {d : ℝ}
    {m : MvPolynomial σ K} :
    m ∈ reducedMonomialsLE σ K d ↔
      ∃ s ∈ reducedExponentsLE σ K d, monomial s (1 : K) = m :=
  Iff.rfl

/-- Submodule of `MvPolynomial σ K` spanned by reduced (`q`-power-free) monomials of total degree
at most `d : ℝ`. -/
noncomputable def restrictReducedTotalDegree (σ K : Type*) [CommSemiring K] [Fintype K] (d : ℝ) :
    Submodule K (MvPolynomial σ K) :=
  Submodule.span K (reducedMonomialsLE σ K d)

theorem restrictReducedTotalDegree_eq_restrictSupport (σ K : Type*) [CommSemiring K] [Fintype K]
    (d : ℝ) :
    restrictReducedTotalDegree σ K d = restrictSupport K (reducedExponentsLE σ K d) :=
  (AddMonoidAlgebra.supported_eq_span_single K (reducedExponentsLE σ K d)).symm

@[grind =]
theorem mem_restrictReducedTotalDegree {σ K : Type*} [CommSemiring K] [Fintype K] {d : ℝ}
    {p : MvPolynomial σ K} :
    p ∈ restrictReducedTotalDegree σ K d ↔
      ∀ s ∈ p.support, (∀ i : σ, s i ≤ Fintype.card K - 1) ∧ (s.degree : ℝ) ≤ d := by
  rw [restrictReducedTotalDegree_eq_restrictSupport, restrictSupport,
    AddMonoidAlgebra.mem_supported]
  rfl

theorem monomial_mem_restrictReducedTotalDegree {σ K : Type*} [CommSemiring K] [Fintype K]
    {d : ℝ} {s : σ →₀ ℕ} (hs : s ∈ reducedExponentsLE σ K d) (c : K) :
    monomial s c ∈ restrictReducedTotalDegree σ K d := by
  rw [mem_restrictReducedTotalDegree]
  intro t ht
  have hts : t = s := Finset.mem_singleton.mp (support_monomial_subset ht)
  exact hts ▸ hs

@[gcongr]
theorem restrictReducedTotalDegree_mono {σ K : Type*} [CommSemiring K] [Fintype K]
    {d₁ d₂ : ℝ} (h : d₁ ≤ d₂) :
    restrictReducedTotalDegree σ K d₁ ≤ restrictReducedTotalDegree σ K d₂ :=
  Submodule.span_mono (Set.image_mono (reducedExponentsLE_mono h))

theorem restrictReducedTotalDegree_le_restrictDegree (σ K : Type*) [CommSemiring K] [Fintype K]
    (d : ℝ) :
    restrictReducedTotalDegree σ K d ≤ restrictDegree σ K (Fintype.card K - 1) := by
  intro p hp
  rw [mem_restrictDegree]
  intro s hs
  exact ((mem_restrictReducedTotalDegree.mp hp) s hs).1

@[simp]
theorem restrictReducedTotalDegree_of_neg (σ K : Type*) [CommSemiring K] [Fintype K]
    {d : ℝ} (hd : d < 0) :
    restrictReducedTotalDegree σ K d = ⊥ := by
  rw [restrictReducedTotalDegree, reducedMonomialsLE, reducedExponentsLE_of_neg σ K hd,
    Set.image_empty, Submodule.span_empty]

/-- For `0 ≤ d`, `restrictReducedTotalDegree σ K d` coincides with the intersection of
`restrictDegree σ K (Fintype.card K - 1)` and `restrictTotalDegree σ K ⌊d⌋₊`. -/
theorem restrictReducedTotalDegree_eq_inf (σ K : Type*) [CommSemiring K] [Fintype K]
    {d : ℝ} (hd : 0 ≤ d) :
    restrictReducedTotalDegree σ K d =
      restrictDegree σ K (Fintype.card K - 1) ⊓ restrictTotalDegree σ K ⌊d⌋₊ := by
  ext p
  rw [mem_restrictReducedTotalDegree, Submodule.mem_inf, mem_restrictDegree,
    mem_restrictTotalDegree, totalDegree, Finset.sup_le_iff]
  constructor
  · intro h
    refine ⟨fun s hs ↦ (h s hs).1, fun s hs ↦ (Nat.le_floor_iff hd).mpr ?_⟩
    exact (h s hs).2
  · rintro ⟨hdeg, htot⟩ s hs
    exact ⟨hdeg s hs, (Nat.le_floor_iff hd).mp (htot s hs)⟩

/-- Canonical monomial basis of `restrictReducedTotalDegree σ K d` indexed by
`reducedExponentsLE σ K d`. -/
noncomputable def restrictReducedTotalDegreeBasis (σ K : Type*) [CommSemiring K] [Fintype K]
    (d : ℝ) :
    Module.Basis (reducedExponentsLE σ K d) K (restrictReducedTotalDegree σ K d) :=
  (basisRestrictSupport K (reducedExponentsLE σ K d)).map
    (LinearEquiv.ofEq _ _ (restrictReducedTotalDegree_eq_restrictSupport σ K d).symm)

@[simp]
theorem coe_restrictReducedTotalDegreeBasis (σ K : Type*) [CommSemiring K] [Fintype K]
    (d : ℝ) (s : reducedExponentsLE σ K d) :
    ((restrictReducedTotalDegreeBasis σ K d s : restrictReducedTotalDegree σ K d) :
        MvPolynomial σ K) =
      monomial s.1 (1 : K) := by
  classical
  have hmem : monomial s.1 (1 : K) ∈ restrictReducedTotalDegree σ K d :=
    monomial_mem_restrictReducedTotalDegree s.2 (1 : K)
  suffices h : restrictReducedTotalDegreeBasis σ K d s = ⟨monomial s.1 (1 : K), hmem⟩ by
    exact congrArg Subtype.val h
  rw [Module.Basis.apply_eq_iff]
  ext t
  change (monomial s.1 (1 : K)).coeff t.1 = (Finsupp.single s (1 : K)) t
  rw [coeff_monomial, Finsupp.single_apply]
  by_cases hts : s = t
  · subst hts; simp
  · have hval : s.1 ≠ t.1 := fun h ↦ hts (Subtype.ext h)
    simp [hts, hval]

/-- Number of reduced (`q`-power-free) monomials in variables indexed by `σ` over `K` of total
degree at most `d : ℝ`. -/
noncomputable def reducedMonomialCount (σ K : Type*) [Fintype K] (d : ℝ) : ℕ :=
  Nat.card (reducedExponentsLE σ K d)

theorem reducedMonomialCount_eq_natCard (σ K : Type*) [Fintype K] (d : ℝ) :
    reducedMonomialCount σ K d = Nat.card (reducedExponentsLE σ K d) := by
  rfl

/-- Over a finite index set `σ`, `reducedExponents σ K` is a finite set. -/
theorem finite_reducedExponents (σ K : Type*) [Finite σ] [Fintype K] :
    (reducedExponents σ K).Finite :=
  (Set.Finite.pi' fun _ : σ ↦ Set.finite_le_nat (Fintype.card K - 1)).preimage
    DFunLike.coe_injective.injOn

/-- Over a finite index set `σ`, `reducedExponentsLE σ K d` is a finite set. -/
theorem finite_reducedExponentsLE (σ K : Type*) [Finite σ] [Fintype K] (d : ℝ) :
    (reducedExponentsLE σ K d).Finite :=
  (finite_reducedExponents σ K).subset (reducedExponentsLE_subset_reducedExponents σ K d)

private lemma eq_zero_of_degree_eq_zero {σ : Type*} {s : σ →₀ ℕ} (h : s.degree = 0) :
    s = 0 := by
  ext i
  change s i = 0
  by_contra hi
  have hle : s i ≤ s.degree :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)
  omega

private lemma degree_eq_sum_univ {σ : Type*} [Fintype σ] (s : σ →₀ ℕ) :
    s.degree = ∑ i : σ, s i := by
  classical
  change (∑ i ∈ s.support, s i) = ∑ i : σ, s i
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi

/-- Over any nontrivial commutative semiring `K`, `reducedMonomialCount σ K d` equals the
cardinality of the set `reducedMonomialsLE σ K d` of basis monomials. -/
theorem natCard_reducedMonomialsLE (σ K : Type*) [CommSemiring K] [Nontrivial K] [Fintype K]
    (d : ℝ) :
    Nat.card (reducedMonomialsLE σ K d) = reducedMonomialCount σ K d := by
  rw [reducedMonomialsLE, reducedMonomialCount_eq_natCard]
  exact Nat.card_image_of_injective (monomial_left_injective one_ne_zero) _

instance instModuleFreeRestrictReducedTotalDegree (σ K : Type*) [CommSemiring K] [Fintype K]
    (d : ℝ) :
    Module.Free K (restrictReducedTotalDegree σ K d) :=
  Module.Free.of_basis (restrictReducedTotalDegreeBasis σ K d)

instance instModuleFiniteRestrictReducedTotalDegree (σ K : Type*) [Finite σ] [CommSemiring K]
    [Fintype K] (d : ℝ) :
    Module.Finite K (restrictReducedTotalDegree σ K d) := by
  have : Finite (reducedExponentsLE σ K d) := (finite_reducedExponentsLE σ K d).to_subtype
  exact Module.Finite.of_basis (restrictReducedTotalDegreeBasis σ K d)

/-- When `K` is nontrivial and `0 ≤ d`, `restrictReducedTotalDegree σ K d` contains the nonzero
constant polynomial `1` and is therefore nontrivial. -/
theorem nontrivial_restrictReducedTotalDegree (σ K : Type*) [CommSemiring K] [Nontrivial K]
    [Fintype K] {d : ℝ} (hd : 0 ≤ d) :
    Nontrivial (restrictReducedTotalDegree σ K d) := by
  refine ⟨⟨0, Submodule.zero_mem _⟩,
    ⟨1, ?_⟩, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩
  simpa using monomial_mem_restrictReducedTotalDegree ((zero_mem_reducedExponentsLE σ K d).mpr hd)
    (1 : K)

@[simp]
theorem reducedMonomialCount_of_neg (σ K : Type*) [Fintype K] {d : ℝ} (hd : d < 0) :
    reducedMonomialCount σ K d = 0 := by
  rw [reducedMonomialCount_eq_natCard, reducedExponentsLE_of_neg σ K hd]
  simp

@[simp]
theorem reducedMonomialCount_zero (σ K : Type*) [Fintype K] :
    reducedMonomialCount σ K 0 = 1 := by
  rw [reducedMonomialCount_eq_natCard]
  have heq : reducedExponentsLE σ K 0 = {(0 : σ →₀ ℕ)} := by
    ext s
    simp only [mem_reducedExponentsLE, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, hdeg⟩
      have h0 : s.degree = 0 := Nat.le_zero.mp (by exact_mod_cast hdeg)
      exact eq_zero_of_degree_eq_zero h0
    · rintro rfl
      simp
  rw [heq, Nat.card_unique]

@[gcongr]
theorem reducedMonomialCount_mono {σ K : Type*} [Finite σ] [Fintype K] {d₁ d₂ : ℝ}
    (h : d₁ ≤ d₂) :
    reducedMonomialCount σ K d₁ ≤ reducedMonomialCount σ K d₂ :=
  Nat.card_mono (finite_reducedExponentsLE σ K d₂) (reducedExponentsLE_mono h)

theorem reducedMonomialCount_pos {σ K : Type*} [Finite σ] [Fintype K] {d : ℝ} (hd : 0 ≤ d) :
    0 < reducedMonomialCount σ K d := by
  calc
    0 < 1 := Nat.zero_lt_one
    _ = reducedMonomialCount σ K 0 := (reducedMonomialCount_zero σ K).symm
    _ ≤ reducedMonomialCount σ K d := reducedMonomialCount_mono hd

/-- Over a finite field `K` and finite index set `σ`, the `K`-dimension of
`restrictReducedTotalDegree σ K d` equals `reducedMonomialCount σ K d`. -/
theorem finrank_restrictReducedTotalDegree (σ K : Type*) [Field K] [Fintype K] [Finite σ]
    (d : ℝ) :
    Module.finrank K (restrictReducedTotalDegree σ K d) = reducedMonomialCount σ K d := by
  have : Finite (reducedExponentsLE σ K d) := (finite_reducedExponentsLE σ K d).to_subtype
  rw [Module.finrank_eq_nat_card_basis (restrictReducedTotalDegreeBasis σ K d),
    reducedMonomialCount_eq_natCard]

/-- Over a finite type `σ` and nonempty finite type `K`, `reducedExponents σ K` has cardinality
`Fintype.card K ^ Fintype.card σ`. -/
theorem natCard_reducedExponents (σ K : Type*) [Fintype σ] [Fintype K] [Nonempty K] :
    Nat.card (reducedExponents σ K) = Fintype.card K ^ Fintype.card σ := by
  classical
  have hpos : 0 < Fintype.card K := Fintype.card_pos
  let e : reducedExponents σ K ≃ (σ → Fin (Fintype.card K)) :=
    { toFun := fun s i ↦ ⟨s.1 i, Nat.lt_of_le_pred hpos (s.2 i)⟩
      invFun := fun f ↦
        ⟨Finsupp.equivFunOnFinite.symm fun i ↦ (f i).1,
          fun i ↦ by
            change (f i).1 ≤ Fintype.card K - 1
            exact Nat.le_sub_one_of_lt (f i).2⟩
      left_inv := fun s ↦ by
        ext i
        simp
      right_inv := fun f ↦ by
        ext i
        simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

/-- Degree-reversing exponent involution sending `s : σ →₀ ℕ` to the multi-index
`i ↦ (Fintype.card K - 1) - s i`. -/
noncomputable def complementReducedExponent (σ K : Type*) [Finite σ] [Fintype K]
    (s : σ →₀ ℕ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i : σ ↦ (Fintype.card K - 1) - s i

@[simp, grind =]
theorem complementReducedExponent_apply (σ K : Type*) [Finite σ] [Fintype K]
    (s : σ →₀ ℕ) (i : σ) :
    complementReducedExponent σ K s i = (Fintype.card K - 1) - s i := by
  simp [complementReducedExponent]

theorem complementReducedExponent_mem {σ K : Type*} [Finite σ] [Fintype K] {s : σ →₀ ℕ} :
    complementReducedExponent σ K s ∈ reducedExponents σ K :=
  fun i ↦ by
    rw [complementReducedExponent_apply]
    exact Nat.sub_le _ _

theorem complementReducedExponent_involutive {σ K : Type*} [Finite σ] [Fintype K] {s : σ →₀ ℕ}
    (hs : s ∈ reducedExponents σ K) :
    complementReducedExponent σ K (complementReducedExponent σ K s) = s := by
  ext i
  rw [complementReducedExponent_apply, complementReducedExponent_apply]
  exact Nat.sub_sub_self (hs i)

theorem degree_le_of_mem_reducedExponents {σ K : Type*} [Fintype σ] [Fintype K] {s : σ →₀ ℕ}
    (hs : s ∈ reducedExponents σ K) :
    s.degree ≤ (Fintype.card K - 1) * Fintype.card σ := by
  rw [degree_eq_sum_univ]
  calc
    (∑ i : σ, s i) ≤ ∑ _i : σ, (Fintype.card K - 1) := Finset.sum_le_sum fun i _ ↦ hs i
    _ = (Fintype.card K - 1) * Fintype.card σ := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

theorem degree_complementReducedExponent_add {σ K : Type*} [Fintype σ] [Fintype K] {s : σ →₀ ℕ}
    (hs : s ∈ reducedExponents σ K) :
    (complementReducedExponent σ K s).degree + s.degree =
      (Fintype.card K - 1) * Fintype.card σ := by
  rw [degree_eq_sum_univ, degree_eq_sum_univ, ← Finset.sum_add_distrib]
  calc
    (∑ i : σ, (complementReducedExponent σ K s i + s i)) =
        ∑ _i : σ, (Fintype.card K - 1) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [complementReducedExponent_apply]
      exact Nat.sub_add_cancel (hs i)
    _ = (Fintype.card K - 1) * Fintype.card σ := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- Complement symmetry of reduced monomial counts: for any `d : ℝ`, the total number
`Fintype.card K ^ Fintype.card σ` of reduced monomials is at most the sum of the counts below `d`
and below `(Fintype.card K - 1) * Fintype.card σ - d`. -/
theorem pow_card_le_reducedMonomialCount_add_sub (σ K : Type*) [Fintype σ] [Fintype K]
    [Nonempty K] (d : ℝ) :
    Fintype.card K ^ Fintype.card σ ≤
      reducedMonomialCount σ K d +
        reducedMonomialCount σ K (((Fintype.card K - 1 : ℕ) * Fintype.card σ : ℕ) - d) := by
  classical
  let E := reducedExponents σ K
  let E₁ := reducedExponentsLE σ K d
  let E₂ := E \ E₁
  have hE_fin : E.Finite := finite_reducedExponents σ K
  have hE₁_sub : E₁ ⊆ E := reducedExponentsLE_subset_reducedExponents σ K d
  have hpart : Nat.card E = Nat.card E₁ + Nat.card E₂ := by
    have h1 : E₁ ∪ E₂ = E := Set.union_sdiff_cancel hE₁_sub
    have hdisj : Disjoint E₁ E₂ := disjoint_sdiff_self_right
    rw [← h1]
    exact Set.ncard_union_eq hdisj (hE_fin.subset hE₁_sub) (hE_fin.subset Set.sdiff_subset)
  have hinj : Set.InjOn (complementReducedExponent σ K) E₂ := by
    intro s₁ hs₁ s₂ hs₂ heq
    have h1 := complementReducedExponent_involutive hs₁.1
    have h2 := complementReducedExponent_involutive hs₂.1
    rw [heq] at h1
    exact h1.symm.trans h2
  have himg :
      complementReducedExponent σ K '' E₂ ⊆
        reducedExponentsLE σ K (((Fintype.card K - 1 : ℕ) * Fintype.card σ : ℕ) - d) := by
    rintro _ ⟨s, ⟨hsE, hsnot⟩, rfl⟩
    refine ⟨complementReducedExponent_mem, ?_⟩
    have hgt : d < (s.degree : ℝ) := by
      by_contra hle
      exact hsnot ⟨hsE, not_lt.mp hle⟩
    have hsum :
        ((complementReducedExponent σ K s).degree : ℝ) + (s.degree : ℝ) =
          (((Fintype.card K - 1 : ℕ) * Fintype.card σ : ℕ) : ℝ) := by
      exact_mod_cast degree_complementReducedExponent_add hsE
    linarith
  have hcard₂ :
      Nat.card E₂ ≤
        reducedMonomialCount σ K (((Fintype.card K - 1 : ℕ) * Fintype.card σ : ℕ) - d) := by
    rw [reducedMonomialCount_eq_natCard]
    calc
      Nat.card E₂ = Nat.card (complementReducedExponent σ K '' E₂) :=
        (Nat.card_image_of_injOn hinj).symm
      _ ≤ Nat.card
            (reducedExponentsLE σ K (((Fintype.card K - 1 : ℕ) * Fintype.card σ : ℕ) - d)) :=
        Nat.card_mono (finite_reducedExponentsLE σ K _) himg
  rw [← natCard_reducedExponents σ K, hpart, ← reducedMonomialCount_eq_natCard]
  exact Nat.add_le_add_left hcard₂ _

/-- Subtracted form of complement symmetry: the number of reduced monomials of total degree
strictly exceeding `d` is at most
`reducedMonomialCount σ K (((Fintype.card K - 1) * Fintype.card σ : ℕ) - d)`. -/
theorem pow_card_sub_reducedMonomialCount_le (σ K : Type*) [Fintype σ] [Fintype K]
    [Nonempty K] (d : ℝ) :
    Fintype.card K ^ Fintype.card σ - reducedMonomialCount σ K d ≤
      reducedMonomialCount σ K (((Fintype.card K - 1 : ℕ) * Fintype.card σ : ℕ) - d) :=
  Nat.sub_le_iff_le_add'.mpr (pow_card_le_reducedMonomialCount_add_sub σ K d)

end Filtration

end PaperLib.MvPolynomial

/-! ### 3. Maximal Support in Function Subspaces -/

namespace PaperLib

/-- Over any field `K` and finite type `X`, every `K`-linear subspace `V ≤ (X → K)` contains an
element `f ∈ V` whose nonzero locus `{x : X | f x ≠ 0}` has cardinality at least
`Module.finrank K V`. -/
theorem Submodule.exists_mem_finrank_le_natCard_support {K X : Type*} [Field K] [Finite X]
    (V : Submodule K (X → K)) :
    ∃ f ∈ V, Module.finrank K V ≤ Nat.card {x : X // f x ≠ 0} := by
  classical
  cases nonempty_fintype X
  let supp : (X → K) → Finset X := fun g ↦ Finset.univ.filter fun x : X ↦ g x ≠ 0
  let sizes : Finset ℕ := (Finset.Iic (Fintype.card X)).filter fun k ↦ ∃ g ∈ V, (supp g).card = k
  have h0_mem : 0 ∈ sizes := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_Iic.mpr (Nat.zero_le _), 0, V.zero_mem, ?_⟩
    simp [supp]
  have hne : sizes.Nonempty := ⟨0, h0_mem⟩
  have hmax_mem : sizes.max' hne ∈ sizes := Finset.max'_mem sizes hne
  obtain ⟨_, f, hfV, hfsupp⟩ := Finset.mem_filter.mp hmax_mem
  refine ⟨f, hfV, ?_⟩
  let Sf : Finset X := supp f
  let r : V →ₗ[K] (Sf → K) :=
    { toFun := fun g x ↦ g.1 x.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective r := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro g hg
    by_contra hg0
    have hg_ne : (g : X → K) ≠ 0 := fun h ↦ hg0 (Subtype.ext h)
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : X, g.1 x₀ ≠ 0 := Function.ne_iff.mp hg_ne
    have hg_vanish : ∀ x ∈ Sf, g.1 x = 0 := fun x hx ↦
      congrFun (LinearMap.mem_ker.mp hg) ⟨x, hx⟩
    have hx₀_not : x₀ ∉ Sf := fun hx ↦ hx₀ (hg_vanish x₀ hx)
    have hfx₀ : f x₀ = 0 := by
      by_contra hfx
      exact hx₀_not (Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hfx⟩)
    have hsub : insert x₀ Sf ⊆ supp (f + g.1) := by
      intro x hx
      rw [Finset.mem_insert] at hx
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ x, ?_⟩
      rcases hx with rfl | hxSf
      · simp [hfx₀, hx₀]
      · have hgx : g.1 x = 0 := hg_vanish x hxSf
        have hfx : f x ≠ 0 := (Finset.mem_filter.mp hxSf).2
        simp [hgx, hfx]
    have hcard_gt : Sf.card < (supp (f + g.1)).card := by
      calc
        Sf.card < (insert x₀ Sf).card := by rw [Finset.card_insert_of_notMem hx₀_not]; omega
        _ ≤ (supp (f + g.1)).card := Finset.card_le_card hsub
    have hfg_mem : (supp (f + g.1)).card ∈ sizes := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_Iic.mpr (Finset.card_le_univ _), f + g.1, V.add_mem hfV g.2, rfl⟩
    have hle_max : (supp (f + g.1)).card ≤ sizes.max' hne := Finset.le_max' sizes _ hfg_mem
    change Sf.card = sizes.max' hne at hfsupp
    omega
  have hfin : Module.finrank K V ≤ Module.finrank K (Sf → K) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hfin
  have hcard_eq : Sf.card = Nat.card {x : X // f x ≠ 0} := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        invFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ x.1, x.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  exact hcard_eq ▸ hfin

end PaperLib
