module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.KrullDimension.Basic

import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# Algebra Generation Rank and Quantitative Homomorphism Bounds

This module defines the `ℕ∞`-valued generation rank `PaperLib.Algebra.genRank R A` of an
`R`-algebra `A` together with its guarded `ℕ`-valued specialization
`PaperLib.Algebra.finGenRank R A` for finite-type algebras, establishes functorial permanence and
exact polynomial-ring computations, and proves quantitative cardinality bounds and domain-valued
finiteness theorems for `R`-algebra homomorphisms extending `TauCeti.RingTheory.FiniteType.AlgHom`.

## Main definitions

* `PaperLib.Algebra.genRank`: minimal extended cardinality in `ℕ∞` of a subset `s : Set A`
  satisfying `Algebra.adjoin R s = ⊤`, taking value `⊤` if and only if `¬ Algebra.FiniteType R A`.
* `PaperLib.Algebra.finGenRank`: `ℕ`-valued generation rank under `[Algebra.FiniteType R A]`,
  bridged by `PaperLib.Algebra.coe_finGenRank` and
  `PaperLib.Algebra.exists_finset_card_eq_finGenRank`.

## Main results

* `PaperLib.Algebra.genRank_eq_zero_iff`, `PaperLib.Algebra.genRank_le_one_iff`,
  `PaperLib.Algebra.genRank_polynomial`: low-rank characterizations for quotient-of-base and
  monogenic algebras.
* `PaperLib.Algebra.genRank_le_of_surjective`, `PaperLib.Algebra.genRank_congr`,
  `PaperLib.Algebra.genRank_quotient_le`, `PaperLib.Algebra.genRank_trans_le`,
  `PaperLib.Algebra.genRank_baseChange_le`, `PaperLib.Algebra.genRank_tensorProduct_le`,
  `PaperLib.Algebra.genRank_prod_le`, `PaperLib.Algebra.genRank_prod_self`,
  `PaperLib.Algebra.genRank_int_prod_self`: surjective monotonicity, tower subadditivity, base
  change, tensor subadditivity, and sharp binary product bounds.
* `PaperLib.Algebra.ringKrullDim_le_genRank`, `PaperLib.Algebra.ringKrullDim_le_finGenRank`,
  `PaperLib.MvPolynomial.not_finiteType_of_infinite`,
  `PaperLib.MvPolynomial.finiteType_iff_finite`, `PaperLib.MvPolynomial.genRank_eq_enatCard`,
  `PaperLib.MvPolynomial.finGenRank_eq_natCard`: Krull dimension lower bound over a field and
  exact generation rank of `MvPolynomial ι R` for arbitrary index types `ι`.
* `PaperLib.AlgHom.evalSet_injective`, `PaperLib.AlgHom.natCard_le_pow_of_adjoin_eq_top`,
  `PaperLib.AlgHom.natCard_le_pow_of_genRank_le`, `PaperLib.AlgHom.natCard_le_pow_finGenRank`:
  quantitative bounds on `Nat.card (A →ₐ[R] B)` for finite target algebras `B`.
* `PaperLib.AlgHom.finite_of_adjoin_eq_top_of_aeval_eq_zero`,
  `PaperLib.AlgHom.natCard_le_prod_natDegree_of_aeval_eq_zero`,
  `PaperLib.AlgHom.finite_of_finiteType_of_isIntegral`, `PaperLib.Module.Finite.finite_algHom`:
  finiteness and degree-product bounds for homomorphisms into integral domains and
  zero-divisor-free commutative rings, complemented by sharpness and exact-count witnesses
  `PaperLib.AdjoinRoot.natCard_algHom_X_sq_add_one_int` and
  `PaperLib.AdjoinRoot.infinite_algHom_X_sq_rat`.

## References

* Hideyuki Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1987,
  DOI `10.1017/cbo9781139171762`.
* Serge Lang, *Algebra*, Springer, 2002, DOI `10.1007/978-1-4613-0041-0`.
-/

public section

open scoped TensorProduct

namespace PaperLib

namespace Algebra

section Basic

/-- The **generation rank** of an `R`-algebra `A` is the minimal extended cardinality `s.encard` in
`ℕ∞` of a subset `s : Set A` that generates `A` over `R` (`Algebra.adjoin R s = ⊤`). It is finite
if and only if `Algebra.FiniteType R A` holds, and equals `⊤` otherwise. -/
noncomputable def genRank (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] : ℕ∞ :=
  sInf { n : ℕ∞ | ∃ s : Set A, s.encard = n ∧ Algebra.adjoin R s = ⊤ }

/-- Explicit definitional unfolding of `Algebra.genRank`. -/
theorem genRank_def (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] :
    genRank R A = sInf { n : ℕ∞ | ∃ s : Set A, s.encard = n ∧ Algebra.adjoin R s = ⊤ } := by
  rfl

/-- Any generating subset `s : Set A` bounds `Algebra.genRank R A` above by `s.encard`. -/
theorem genRank_le_encard_of_adjoin_eq_top {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] {s : Set A} (hs : Algebra.adjoin R s = ⊤) :
    genRank R A ≤ s.encard :=
  csInf_le (OrderBot.bddBelow _) ⟨s, rfl, hs⟩

/-- Any finite generating set `s : Finset A` bounds `Algebra.genRank R A` above by `s.card`. -/
theorem genRank_le_finset_card_of_adjoin_eq_top {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] {s : Finset A} (hs : Algebra.adjoin R (s : Set A) = ⊤) :
    genRank R A ≤ s.card := by
  simpa using genRank_le_encard_of_adjoin_eq_top hs

/-- Because `ℕ∞` is well-ordered, `Algebra.genRank R A` is attained by an actual generating subset
`s : Set A`. -/
theorem exists_set_encard_eq_genRank (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] :
    ∃ s : Set A, s.encard = genRank R A ∧ Algebra.adjoin R s = ⊤ := by
  have hmem : (Set.univ : Set A).encard ∈
      { n : ℕ∞ | ∃ s : Set A, s.encard = n ∧ Algebra.adjoin R s = ⊤ } :=
    ⟨Set.univ, rfl, eq_top_iff.mpr fun x _ ↦ Algebra.subset_adjoin (Set.mem_univ x)⟩
  exact csInf_mem ⟨_, hmem⟩

/-- The generation rank of `A` over `R` is at most a natural number `n` if and only if `A` admits a
generating `Finset` of cardinality at most `n`. -/
theorem genRank_le_nat_iff {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (n : ℕ) :
    genRank R A ≤ n ↔ ∃ s : Finset A, s.card ≤ n ∧ Algebra.adjoin R (s : Set A) = ⊤ := by
  constructor
  · intro h
    obtain ⟨t, htc, hta⟩ := exists_set_encard_eq_genRank R A
    obtain ⟨htf, m, hmc, hmn⟩ := Set.encard_le_coe_iff.mp (htc.trans_le h)
    refine ⟨htf.toFinset, ?_, by simpa using hta⟩
    have hcard : (htf.toFinset.card : ℕ∞) = m := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset, hmc]
    exact (Nat.cast_injective hcard).le.trans hmn
  · rintro ⟨s, hsc, hsa⟩
    exact (genRank_le_finset_card_of_adjoin_eq_top hsa).trans (Nat.cast_le.mpr hsc)

/-- The generation rank of `A` over `R` is finite (`< ⊤`) if and only if `A` is of finite type
over `R`. -/
@[simp, grind =]
theorem genRank_lt_top_iff {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] :
    genRank R A < ⊤ ↔ Algebra.FiniteType R A := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp h.ne
    obtain ⟨s, -, hs⟩ := (genRank_le_nat_iff n).mp hn.symm.le
    exact ⟨⟨s, hs⟩⟩
  · rintro ⟨s, hs⟩
    exact (genRank_le_finset_card_of_adjoin_eq_top hs).trans_lt (ENat.natCast_lt_top s.card)

/-- The generation rank equals `⊤` if and only if `A` is not of finite type over `R`. -/
theorem genRank_eq_top_iff {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] :
    genRank R A = ⊤ ↔ ¬ Algebra.FiniteType R A := by
  rw [← genRank_lt_top_iff, not_lt_top_iff]

/-- Guarded natural-number generation rank of a finite-type `R`-algebra `A`. -/
noncomputable def finGenRank (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]
    [Algebra.FiniteType R A] : ℕ :=
  (ENat.ne_top_iff_exists.mp (genRank_lt_top_iff.mpr ‹_›).ne).choose

/-- For a finite-type `R`-algebra `A`, casting `Algebra.finGenRank R A` to `ℕ∞` recovers
`Algebra.genRank R A`. -/
@[simp, grind =]
theorem coe_finGenRank (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]
    [Algebra.FiniteType R A] :
    (finGenRank R A : ℕ∞) = genRank R A :=
  (ENat.ne_top_iff_exists.mp (genRank_lt_top_iff.mpr ‹_›).ne).choose_spec

/-- Any finite generating set of a finite-type algebra `A` has cardinality at least
`Algebra.finGenRank R A`. -/
theorem finGenRank_le_finset_card_of_adjoin_eq_top {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [Algebra.FiniteType R A] {s : Finset A}
    (hs : Algebra.adjoin R (s : Set A) = ⊤) :
    finGenRank R A ≤ s.card :=
  Nat.cast_le.mp ((coe_finGenRank R A).trans_le (genRank_le_finset_card_of_adjoin_eq_top hs))

/-- Characterization of upper bounds on `Algebra.finGenRank R A` via generating `Finset`s. -/
theorem finGenRank_le_iff {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Algebra.FiniteType R A] {n : ℕ} :
    finGenRank R A ≤ n ↔ ∃ s : Finset A, s.card ≤ n ∧ Algebra.adjoin R (s : Set A) = ⊤ := by
  rw [← Nat.cast_le (α := ℕ∞), coe_finGenRank, genRank_le_nat_iff]

/-- Every finite-type `R`-algebra `A` admits a finite generating set of exact cardinality
`Algebra.finGenRank R A`. -/
theorem exists_finset_card_eq_finGenRank (R A : Type*) [CommSemiring R] [Semiring A]
    [Algebra R A] [Algebra.FiniteType R A] :
    ∃ s : Finset A, s.card = finGenRank R A ∧ Algebra.adjoin R (s : Set A) = ⊤ := by
  obtain ⟨s, hs_le, hs_adj⟩ := finGenRank_le_iff.mp (le_rfl : finGenRank R A ≤ finGenRank R A)
  exact ⟨s, hs_le.antisymm (finGenRank_le_finset_card_of_adjoin_eq_top hs_adj), hs_adj⟩

/-- An `R`-algebra `A` has generation rank `0` if and only if `algebraMap R A` is surjective. -/
@[simp, grind =]
theorem genRank_eq_zero_iff {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] :
    genRank R A = 0 ↔ Function.Surjective (algebraMap R A) := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, genRank_le_nat_iff]
  constructor
  · rintro ⟨s, hs0, hsa⟩ y
    rw [Nat.le_zero, Finset.card_eq_zero] at hs0
    subst hs0
    rw [Finset.coe_empty, Algebra.adjoin_empty] at hsa
    exact Algebra.mem_bot.mp (hsa ▸ Algebra.mem_top)
  · intro hsurj
    refine ⟨∅, le_rfl, eq_top_iff.mpr fun y _ ↦ ?_⟩
    rw [Finset.coe_empty, Algebra.adjoin_empty]
    exact Algebra.mem_bot.mpr (hsurj y)

/-- A commutative semiring `R` has generation rank `0` over itself. -/
@[simp]
theorem genRank_self (R : Type*) [CommSemiring R] : genRank R R = 0 :=
  genRank_eq_zero_iff.mpr Function.surjective_id

/-- Every subsingleton `R`-algebra has generation rank `0`. -/
@[simp]
theorem genRank_of_subsingleton (R A : Type*) [CommSemiring R] [Semiring A] [Subsingleton A]
    [Algebra R A] :
    genRank R A = 0 :=
  genRank_eq_zero_iff.mpr fun a ↦ ⟨0, Subsingleton.elim _ a⟩

/-- An `R`-algebra `A` has generation rank at most `1` if and only if it is monogenic over `R`. -/
theorem genRank_le_one_iff {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] :
    genRank R A ≤ 1 ↔ ∃ a : A, Algebra.adjoin R {a} = ⊤ := by
  rw [← Nat.cast_one, genRank_le_nat_iff]
  constructor
  · rintro ⟨s, hs1, hsa⟩
    obtain ⟨a, ha⟩ := Finset.card_le_one_iff_subset_singleton.mp hs1
    refine ⟨a, top_unique ?_⟩
    rw [← hsa]
    exact Algebra.adjoin_mono (by simpa using Finset.coe_subset.mpr ha)
  · rintro ⟨a, ha⟩
    exact ⟨{a}, by simp, by simpa using ha⟩

/-- Over any nontrivial commutative semiring `R`, the univariate polynomial algebra `Polynomial R`
has generation rank `1`. -/
@[simp]
theorem genRank_polynomial (R : Type*) [CommSemiring R] [Nontrivial R] :
    genRank R (Polynomial R) = 1 := by
  refine le_antisymm (genRank_le_one_iff.mpr ⟨Polynomial.X, Polynomial.adjoin_X⟩) ?_
  rw [Order.one_le_iff_ne_zero, Ne, genRank_eq_zero_iff]
  intro hsurj
  obtain ⟨r, hr⟩ := hsurj Polynomial.X
  have h1 := congrArg (fun p : Polynomial R ↦ p.coeff 1) hr
  simp at h1

end Basic

section Permanence

/-- Generation rank is nonincreasing along surjective `R`-algebra homomorphisms. -/
theorem genRank_le_of_surjective {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (hf : Function.Surjective f) :
    genRank R B ≤ genRank R A := by
  obtain ⟨s, hsc, hsa⟩ := exists_set_encard_eq_genRank R A
  rw [← hsc]
  refine (genRank_le_encard_of_adjoin_eq_top (s := f '' s) ?_).trans (Set.encard_image_le f s)
  rw [← AlgHom.map_adjoin, hsa, Algebra.map_top]
  exact eq_top_iff.mpr fun y _ ↦ hf y

/-- Generation rank is invariant under `R`-algebra isomorphism. -/
theorem genRank_congr {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) :
    genRank R A = genRank R B :=
  le_antisymm (genRank_le_of_surjective e.symm.toAlgHom e.symm.surjective)
    (genRank_le_of_surjective e.toAlgHom e.surjective)

/-- Quotienting a commutative `R`-algebra `A` by an ideal does not increase generation rank. -/
theorem genRank_quotient_le (R : Type*) {A : Type*} [CommSemiring R] [CommRing A] [Algebra R A]
    (I : Ideal A) :
    genRank R (A ⧸ I) ≤ genRank R A :=
  genRank_le_of_surjective (Ideal.Quotient.mkₐ R I) (Ideal.Quotient.mkₐ_surjective R I)

/-- **Tower subadditivity of generation rank**: in a scalar tower `R → A → B`, the generation rank
of `B` over `R` is bounded by `Algebra.genRank R A + Algebra.genRank A B`. -/
theorem genRank_trans_le (R A B : Type*) [CommSemiring R] [CommSemiring A] [Semiring B]
    [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B] :
    genRank R B ≤ genRank R A + genRank A B := by
  obtain ⟨s, hsc, hsa⟩ := exists_set_encard_eq_genRank R A
  obtain ⟨t, htc, hta⟩ := exists_set_encard_eq_genRank A B
  rw [← hsc, ← htc]
  let u : Set B := algebraMap A B '' s ∪ t
  refine (genRank_le_encard_of_adjoin_eq_top (s := u) ?_).trans ?_
  · have hsubA : ∀ a : A, algebraMap A B a ∈ Algebra.adjoin R u := fun a ↦ by
      have ha : a ∈ Algebra.adjoin R s := hsa ▸ Algebra.mem_top
      have hmap : algebraMap A B a ∈ (Algebra.adjoin R s).map (IsScalarTower.toAlgHom R A B) :=
        Subalgebra.mem_map.mpr ⟨a, ha, rfl⟩
      rw [AlgHom.map_adjoin] at hmap
      exact Algebra.adjoin_mono Set.subset_union_left hmap
    refine eq_top_iff.mpr fun b _ ↦ ?_
    have hb : b ∈ Algebra.adjoin A t := hta ▸ Algebra.mem_top
    exact Algebra.adjoin_induction
      (fun x hx ↦ Algebra.subset_adjoin (Set.mem_union_right _ hx)) hsubA
      (fun _ _ _ _ hx hy ↦ add_mem hx hy) (fun _ _ _ _ hx hy ↦ mul_mem hx hy) hb
  · exact (Set.encard_union_le _ _).trans (add_le_add_left (Set.encard_image_le _ _) _)

/-- Base change along a homomorphism of commutative semirings `R → S` does not increase generation
rank. -/
theorem genRank_baseChange_le (R S A : Type*) [CommSemiring R] [CommSemiring S] [Semiring A]
    [Algebra R S] [Algebra R A] :
    genRank S (S ⊗[R] A) ≤ genRank R A := by
  obtain ⟨s, hsc, hsa⟩ := exists_set_encard_eq_genRank R A
  rw [← hsc]
  let ι : A →ₐ[R] S ⊗[R] A := Algebra.TensorProduct.includeRight
  refine (genRank_le_encard_of_adjoin_eq_top (s := ι '' s) ?_).trans (Set.encard_image_le ι s)
  refine eq_top_iff.mpr fun z _ ↦ TensorProduct.inductionOn z (fun x a ↦ ?_) fun _ _ hx hy ↦
    add_mem hx hy
  have ha : ι a ∈ Algebra.adjoin R (ι '' s) := by
    rw [← AlgHom.map_adjoin, hsa]
    exact Subalgebra.mem_map.mpr ⟨a, Algebra.mem_top, rfl⟩
  have haS : ι a ∈ Algebra.adjoin S (ι '' s) :=
    Algebra.adjoin_le (S := (Algebra.adjoin S (ι '' s)).restrictScalars R)
      (fun _ hy ↦ Algebra.subset_adjoin hy) ha
  have hxa : x • ι a ∈ Algebra.adjoin S (ι '' s) := Subalgebra.smul_mem _ haS x
  simpa [ι, TensorProduct.smul_tmul'] using hxa

/-- **Tensor product subadditivity**: `Algebra.genRank R (A ⊗[R] B)` is at most the sum of the
generation ranks of `A` and `B` over `R`. -/
theorem genRank_tensorProduct_le (R A B : Type*) [CommSemiring R] [Semiring A] [Semiring B]
    [Algebra R A] [Algebra R B] :
    genRank R (A ⊗[R] B) ≤ genRank R A + genRank R B := by
  obtain ⟨s, hsc, hsa⟩ := exists_set_encard_eq_genRank R A
  obtain ⟨t, htc, hta⟩ := exists_set_encard_eq_genRank R B
  rw [← hsc, ← htc]
  let ιA : A →ₐ[R] A ⊗[R] B := Algebra.TensorProduct.includeLeft
  let ιB : B →ₐ[R] A ⊗[R] B := Algebra.TensorProduct.includeRight
  let u : Set (A ⊗[R] B) := ιA '' s ∪ ιB '' t
  refine (genRank_le_encard_of_adjoin_eq_top (s := u) ?_).trans ?_
  · refine eq_top_iff.mpr fun z _ ↦ TensorProduct.inductionOn z (fun a b ↦ ?_) fun _ _ hx hy ↦
      add_mem hx hy
    have ha : ιA a ∈ Algebra.adjoin R u := by
      refine Algebra.adjoin_mono Set.subset_union_left ?_
      rw [← AlgHom.map_adjoin, hsa]
      exact Subalgebra.mem_map.mpr ⟨a, Algebra.mem_top, rfl⟩
    have hb : ιB b ∈ Algebra.adjoin R u := by
      refine Algebra.adjoin_mono Set.subset_union_right ?_
      rw [← AlgHom.map_adjoin, hta]
      exact Subalgebra.mem_map.mpr ⟨b, Algebra.mem_top, rfl⟩
    simpa [ιA, ιB] using mul_mem ha hb
  · exact (Set.encard_union_le _ _).trans
      (add_le_add (Set.encard_image_le _ _) (Set.encard_image_le _ _))

/-- **Binary product generation bound**: for ring `R`-algebras `A` and `B` over a commutative ring
`R`, adjoining `(a, 0)` for generators of `A`, `(0, b)` for generators of `B`, and the idempotent
`(1, 0)` (with `(0, 1) = 1 - (1, 0)`) bounds `Algebra.genRank R (A × B)` by
`Algebra.genRank R A + Algebra.genRank R B + 1`. -/
theorem genRank_prod_le (R A B : Type*) [CommRing R] [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] :
    genRank R (A × B) ≤ genRank R A + genRank R B + 1 := by
  obtain ⟨s, hsc, hsa⟩ := exists_set_encard_eq_genRank R A
  obtain ⟨t, htc, hta⟩ := exists_set_encard_eq_genRank R B
  rw [← hsc, ← htc]
  let u : Set (A × B) := ((fun a : A ↦ (a, (0 : B))) '' s ∪ (fun b : B ↦ ((0 : A), b)) '' t) ∪
    {((1 : A), (0 : B))}
  refine (genRank_le_encard_of_adjoin_eq_top (s := u) ?_).trans ?_
  · have he₁ : ((1 : A), (0 : B)) ∈ Algebra.adjoin R u :=
      Algebra.subset_adjoin (Set.mem_union_right _ rfl)
    have he₂ : ((0 : A), (1 : B)) ∈ Algebra.adjoin R u := by
      have hsub : (1 : A × B) - ((1 : A), (0 : B)) ∈ Algebra.adjoin R u := sub_mem (one_mem _) he₁
      have heq : (1 : A × B) - ((1 : A), (0 : B)) = ((0 : A), (1 : B)) := by ext <;> simp
      rwa [heq] at hsub
    refine eq_top_iff.mpr fun ⟨a, b⟩ htop ↦ ?_
    clear htop
    have ha_mem : a ∈ Algebra.adjoin R s := hsa ▸ Algebra.mem_top
    have ha : (a, (0 : B)) ∈ Algebra.adjoin R u := by
      induction ha_mem using Algebra.adjoin_induction with
      | mem x hx =>
        exact Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_union_left _ ⟨x, hx, rfl⟩))
      | algebraMap r =>
        have hsm := Subalgebra.smul_mem _ he₁ r
        rwa [Prod.smul_mk, smul_zero, ← Algebra.algebraMap_eq_smul_one] at hsm
      | add _ _ _ _ hx hy => simpa using add_mem hx hy
      | mul _ _ _ _ hx hy => simpa using mul_mem hx hy
    have hb_mem : b ∈ Algebra.adjoin R t := hta ▸ Algebra.mem_top
    have hb : ((0 : A), b) ∈ Algebra.adjoin R u := by
      induction hb_mem using Algebra.adjoin_induction with
      | mem y hy =>
        exact Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_union_right _ ⟨y, hy, rfl⟩))
      | algebraMap r =>
        have hsm := Subalgebra.smul_mem _ he₂ r
        rwa [Prod.smul_mk, smul_zero, ← Algebra.algebraMap_eq_smul_one] at hsm
      | add _ _ _ _ hx hy => simpa using add_mem hx hy
      | mul _ _ _ _ hx hy => simpa using mul_mem hx hy
    simpa [u] using add_mem ha hb
  · refine (Set.encard_union_le _ _).trans ?_
    rw [Set.encard_singleton]
    refine add_le_add_left ((Set.encard_union_le _ _).trans ?_) 1
    exact add_le_add (Set.encard_image_le _ _) (Set.encard_image_le _ _)

/-- **Sharpness of the `+ 1` product term**: for any nontrivial commutative ring `R`, `R × R` has
generation rank `1` over `R` whereas `Algebra.genRank R R = 0`. -/
@[simp]
theorem genRank_prod_self (R : Type*) [CommRing R] [Nontrivial R] :
    genRank R (R × R) = 1 := by
  refine le_antisymm (by simpa using genRank_prod_le R R R) ?_
  rw [Order.one_le_iff_ne_zero, Ne, genRank_eq_zero_iff]
  intro hsurj
  obtain ⟨r, hr⟩ := hsurj (1, 0)
  have h1 : r = 1 := congrArg Prod.fst hr
  have h2 : r = 0 := congrArg Prod.snd hr
  exact one_ne_zero (h1.symm.trans h2)

/-- Concrete sharpness witness over `ℤ`: `Algebra.genRank ℤ (ℤ × ℤ) = 1`. -/
theorem genRank_int_prod_self : genRank ℤ (ℤ × ℤ) = 1 :=
  genRank_prod_self ℤ

end Permanence

section KrullDimension

/-- For any commutative algebra `A` over a field `k`, the Krull dimension `ringKrullDim A` is at
most `Algebra.genRank k A`. -/
theorem ringKrullDim_le_genRank (k A : Type*) [Field k] [CommRing A] [Algebra k A] :
    ringKrullDim A ≤ (genRank k A : WithBot ℕ∞) := by
  by_cases hft : Algebra.FiniteType k A
  · obtain ⟨s, hsc, hsa⟩ := exists_finset_card_eq_finGenRank k A
    let f : MvPolynomial s k →ₐ[k] A := MvPolynomial.aeval Subtype.val
    have hf : Function.Surjective f := by
      intro x
      rw [← AlgHom.mem_range, ← Algebra.adjoin_range_eq_range_aeval, Subtype.range_coe_subtype,
        Finset.setOfPred_mem, hsa]
      exact Algebra.mem_top
    calc
      ringKrullDim A ≤ ringKrullDim (MvPolynomial s k) :=
        ringKrullDim_le_of_surjective f.toRingHom hf
      _ = (genRank k A : WithBot ℕ∞) := by
        rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
          zero_add, Nat.card_eq_fintype_card, Fintype.card_coe, hsc, ← coe_finGenRank k A]
        rfl
  · rw [genRank_eq_top_iff.mpr hft]
    exact le_top

/-- Finite-type specialization bounding `ringKrullDim A` by `Algebra.finGenRank k A`. -/
theorem ringKrullDim_le_finGenRank (k A : Type*) [Field k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] :
    ringKrullDim A ≤ finGenRank k A := by
  simpa only [← WithBot.coe_natCast, coe_finGenRank] using ringKrullDim_le_genRank k A

end KrullDimension

end Algebra

namespace MvPolynomial

/-- Over any commutative semiring `R`, the standard indeterminates bound the generation rank of
`MvPolynomial ι R` above by `ENat.card ι`. -/
theorem genRank_le_enatCard (R ι : Type*) [CommSemiring R] :
    Algebra.genRank R (MvPolynomial ι R) ≤ ENat.card ι := by
  refine (Algebra.genRank_le_encard_of_adjoin_eq_top
    (MvPolynomial.adjoin_range_X :
      Algebra.adjoin R (Set.range (MvPolynomial.X : ι → MvPolynomial ι R)) = ⊤)).trans ?_
  rw [← Set.image_univ]
  exact (Set.encard_image_le MvPolynomial.X Set.univ).trans_eq (Set.encard_univ ι)

/-- Over a nontrivial commutative semiring `R`, a polynomial ring `MvPolynomial ι R` in infinitely
many variables is not of finite type over `R`. -/
theorem not_finiteType_of_infinite {R ι : Type*} [CommSemiring R] [Nontrivial R] [Infinite ι] :
    ¬ Algebra.FiniteType R (MvPolynomial ι R) := by
  rintro ⟨s, hs⟩
  classical
  obtain ⟨i₀, hi₀⟩ := Infinite.exists_notMem_finset (s.biUnion MvPolynomial.vars)
  let g₁ : ι → R := fun i ↦ if i = i₀ then 1 else 0
  have heq : (MvPolynomial.aeval g₁ : MvPolynomial ι R →ₐ[R] R) = MvPolynomial.aeval 0 := by
    refine AlgHom.ext_of_adjoin_eq_top hs fun p hp ↦ ?_
    have hpv : ∀ i ∈ p.vars, g₁ i = 0 := fun i hi ↦ by
      have hne : i ≠ i₀ := fun h ↦ hi₀ (Finset.mem_biUnion.mpr ⟨p, hp, h ▸ hi⟩)
      simp [g₁, hne]
    have h₀ : ∀ i ∈ p.vars, (0 : ι → R) i = 0 := fun _ _ ↦ rfl
    rw [MvPolynomial.aeval_eq_constantCoeff_of_vars hpv,
      MvPolynomial.aeval_eq_constantCoeff_of_vars h₀]
  have hX := DFunLike.congr_fun heq (MvPolynomial.X i₀)
  simp [g₁] at hX

/-- Over any nontrivial commutative semiring `R`, `MvPolynomial ι R` is of finite type over `R`
if and only if `ι` is finite. -/
@[grind =]
theorem finiteType_iff_finite {R ι : Type*} [CommSemiring R] [Nontrivial R] :
    Algebra.FiniteType R (MvPolynomial ι R) ↔ Finite ι :=
  ⟨fun h ↦ by_contra fun hinf ↦ by
    have : Infinite ι := not_finite_iff_infinite.mp hinf
    exact not_finiteType_of_infinite h,
   fun _ ↦ inferInstance⟩

/-- Over any nontrivial commutative ring `R` and arbitrary index type `ι` (empty, finite, or
infinite), the generation rank of `MvPolynomial ι R` over `R` equals `ENat.card ι`. -/
@[simp]
theorem genRank_eq_enatCard (R ι : Type*) [CommRing R] [Nontrivial R] :
    Algebra.genRank R (MvPolynomial ι R) = ENat.card ι := by
  refine le_antisymm (genRank_le_enatCard R ι) ?_
  cases finite_or_infinite ι with
  | inl _ =>
    obtain ⟨m, hm, -⟩ := (⊥ : Ideal R).exists_le_maximal bot_ne_top
    let : Field (R ⧸ m) := Ideal.Quotient.field m
    have hdim := Algebra.ringKrullDim_le_genRank (R ⧸ m) (MvPolynomial ι (R ⧸ m))
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add] at hdim
    have hdim' : ENat.card ι ≤ Algebra.genRank (R ⧸ m) (MvPolynomial ι (R ⧸ m)) := by
      rw [ENat.card_eq_coe_natCard]
      exact WithBot.coe_le_coe.mp hdim
    refine hdim'.trans ?_
    rw [← Algebra.genRank_congr (MvPolynomial.algebraTensorAlgEquiv R (R ⧸ m))]
    exact Algebra.genRank_baseChange_le R (R ⧸ m) (MvPolynomial ι R)
  | inr _ =>
    rw [ENat.card_eq_top_of_infinite, top_le_iff, Algebra.genRank_eq_top_iff]
    exact not_finiteType_of_infinite

/-- Finite-index specialization of `MvPolynomial.genRank_eq_enatCard`. -/
@[simp]
theorem finGenRank_eq_natCard (R ι : Type*) [CommRing R] [Nontrivial R] [Finite ι] :
    Algebra.finGenRank R (MvPolynomial ι R) = Nat.card ι := by
  apply Nat.cast_injective (R := ℕ∞)
  rw [Algebra.coe_finGenRank, genRank_eq_enatCard, ENat.card_eq_coe_natCard]

end MvPolynomial

namespace AlgHom

/-- Restriction of `R`-algebra homomorphisms `A →ₐ[R] B` to a generating subset `s : Set A` is
injective. -/
theorem evalSet_injective {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Semiring B] [Algebra R B] {s : Set A} (hs : Algebra.adjoin R s = ⊤) :
    Function.Injective (fun (φ : A →ₐ[R] B) (x : s) ↦ φ x) :=
  fun _ _ h ↦ AlgHom.ext_of_adjoin_eq_top hs fun x hx ↦ congrFun h ⟨x, hx⟩

/-- If `s : Finset A` generates `A` over `R` and `B` is finite, there are at most
`Nat.card B ^ s.card` `R`-algebra homomorphisms `A →ₐ[R] B`. -/
theorem natCard_le_pow_of_adjoin_eq_top {R A B : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [Semiring B] [Algebra R B] [_root_.Finite B] {s : Finset A}
    (hs : Algebra.adjoin R (s : Set A) = ⊤) :
    Nat.card (A →ₐ[R] B) ≤ Nat.card B ^ s.card := by
  have hle := Nat.card_le_card_of_injective _ (evalSet_injective (B := B) hs)
  simpa [Nat.card_pi, Nat.card_eq_fintype_card] using hle

/-- If `Algebra.genRank R A ≤ n` and `B` is finite, then `Nat.card (A →ₐ[R] B) ≤ Nat.card B ^ n`. -/
theorem natCard_le_pow_of_genRank_le {R A B : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [Semiring B] [Algebra R B] [_root_.Finite B] {n : ℕ}
    (hn : Algebra.genRank R A ≤ n) :
    Nat.card (A →ₐ[R] B) ≤ Nat.card B ^ n := by
  obtain ⟨s, hsc, hsa⟩ := (Algebra.genRank_le_nat_iff n).mp hn
  exact (natCard_le_pow_of_adjoin_eq_top hsa).trans (Nat.pow_le_pow_right Nat.card_pos hsc)

/-- Quantitative strengthening of `Algebra.FiniteType.finite_algHom`: for a finite-type `R`-algebra
`A` and a finite `R`-algebra `B`, `Nat.card (A →ₐ[R] B) ≤ Nat.card B ^ Algebra.finGenRank R A`. -/
theorem natCard_le_pow_finGenRank (R A B : Type*) [CommSemiring R] [Semiring A]
    [Algebra R A] [Algebra.FiniteType R A] [Semiring B] [Algebra R B] [_root_.Finite B] :
    Nat.card (A →ₐ[R] B) ≤ Nat.card B ^ Algebra.finGenRank R A :=
  natCard_le_pow_of_genRank_le (Algebra.coe_finGenRank R A).ge

private theorem exists_inj_pi_roots {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [CommRing B] [IsDomain B] [Algebra R B] [DecidableEq B] {s : Finset A}
    (hs : Algebra.adjoin R (s : Set A) = ⊤) {p : A → Polynomial R}
    (hp0 : ∀ x ∈ s, (p x).map (algebraMap R B) ≠ 0)
    (hpa : ∀ x ∈ s, Polynomial.aeval x (p x) = 0) :
    ∃ f : (A →ₐ[R] B) → ∀ x : s, (((p x.1).map (algebraMap R B)).roots.toFinset),
      Function.Injective f := by
  refine ⟨fun φ x ↦ ⟨φ x.1, Multiset.mem_toFinset.mpr ?_⟩, fun φ ψ h ↦ ?_⟩
  · rw [Polynomial.mem_roots (hp0 x.1 x.2), Polynomial.IsRoot.def, Polynomial.eval_map,
      ← Polynomial.aeval_def, Polynomial.aeval_algHom_apply φ x.1 (p x.1), hpa x.1 x.2, map_zero]
  · exact evalSet_injective hs (funext fun x ↦ congrArg Subtype.val (congrFun h x))

/-- If `s : Finset A` generates `A` over `R` and each `x ∈ s` is annihilated by a polynomial
`p x : Polynomial R` whose image in an integral domain `B` is nonzero, then `A →ₐ[R] B` is
finite. -/
theorem finite_of_adjoin_eq_top_of_aeval_eq_zero {R A B : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [CommRing B] [IsDomain B] [Algebra R B] {s : Finset A}
    (hs : Algebra.adjoin R (s : Set A) = ⊤) {p : A → Polynomial R}
    (hp0 : ∀ x ∈ s, (p x).map (algebraMap R B) ≠ 0)
    (hpa : ∀ x ∈ s, Polynomial.aeval x (p x) = 0) :
    _root_.Finite (A →ₐ[R] B) := by
  classical
  obtain ⟨f, hf⟩ := exists_inj_pi_roots hs hp0 hpa
  exact _root_.Finite.of_injective f hf

/-- **Degree-product bound for homomorphisms into a domain**: if `s : Finset A` generates `A` over
`R` and each `x ∈ s` satisfies `Polynomial.aeval x (p x) = 0` with
`(p x).map (algebraMap R B) ≠ 0` in an integral domain `B`, then `Nat.card (A →ₐ[R] B)` is at most
`∏ x ∈ s, ((p x).map (algebraMap R B)).natDegree`. -/
theorem natCard_le_prod_natDegree_of_aeval_eq_zero {R A B : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [CommRing B] [IsDomain B] [Algebra R B] {s : Finset A}
    (hs : Algebra.adjoin R (s : Set A) = ⊤) {p : A → Polynomial R}
    (hp0 : ∀ x ∈ s, (p x).map (algebraMap R B) ≠ 0)
    (hpa : ∀ x ∈ s, Polynomial.aeval x (p x) = 0) :
    Nat.card (A →ₐ[R] B) ≤ ∏ x ∈ s, ((p x).map (algebraMap R B)).natDegree := by
  classical
  obtain ⟨f, hf⟩ := exists_inj_pi_roots hs hp0 hpa
  calc
    Nat.card (A →ₐ[R] B) ≤
        Nat.card (∀ x : s, (((p x.1).map (algebraMap R B)).roots.toFinset)) :=
      Nat.card_le_card_of_injective f hf
    _ = ∏ x ∈ s, (((p x).map (algebraMap R B)).roots.toFinset).card := by
      rw [Nat.card_pi]
      simp only [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.univ_eq_attach]
      exact Finset.prod_attach s fun x ↦ (((p x).map (algebraMap R B)).roots.toFinset).card
    _ ≤ ∏ x ∈ s, ((p x).map (algebraMap R B)).natDegree :=
      Finset.prod_le_prod fun x _ ↦
        (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)

/-- Every integral finite-type `R`-algebra `A` admits only finitely many `R`-algebra homomorphisms
into any commutative `R`-algebra `B` without nonzero zero-divisors. -/
theorem finite_of_finiteType_of_isIntegral {R A B : Type*} [CommRing R] [Ring A]
    [Algebra R A] [Algebra.FiniteType R A] [Algebra.IsIntegral R A]
    [CommRing B] [NoZeroDivisors B] [Algebra R B] :
    _root_.Finite (A →ₐ[R] B) := by
  cases subsingleton_or_nontrivial B with
  | inl _ => exact _root_.Finite.of_subsingleton
  | inr _ =>
    let : IsDomain B := NoZeroDivisors.to_isDomain B
    obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := A)
    have hint : ∀ x : A, ∃ q : Polynomial R, q.Monic ∧ Polynomial.aeval x q = 0 := fun x ↦ by
      obtain ⟨q, hqm, hqa⟩ := Algebra.IsIntegral.isIntegral (R := R) x
      exact ⟨q, hqm, by simpa [Polynomial.aeval_def] using hqa⟩
    choose p hp_monic hp_aeval using hint
    exact finite_of_adjoin_eq_top_of_aeval_eq_zero hs
      (fun x _ ↦ ((hp_monic x).map (algebraMap R B)).ne_zero)
      (fun x _ ↦ hp_aeval x)

end AlgHom

namespace Module.Finite

/-- Every module-finite `R`-algebra `A` admits only finitely many `R`-algebra homomorphisms into
any commutative `R`-algebra `B` without nonzero zero-divisors. -/
scoped instance finite_algHom {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Module.Finite R A] [CommRing B] [NoZeroDivisors B] [Algebra R B] :
    Finite (A →ₐ[R] B) := by
  have : Algebra.IsIntegral R A := Algebra.IsIntegral.of_finite R A
  exact AlgHom.finite_of_finiteType_of_isIntegral

end Module.Finite

namespace AdjoinRoot

/-- Concrete `[Nontrivial]` exact-cardinality witness: the Gaussian-integer algebra
`AdjoinRoot (X ^ 2 + 1 : Polynomial ℤ)` has exactly `2` `ℤ`-algebra endomorphisms (identity and
conjugation), attaining the degree bound `2`. -/
theorem natCard_algHom_X_sq_add_one_int :
    Nat.card (AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℤ) →ₐ[ℤ]
      AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℤ)) = 2 := by
  set p : Polynomial ℤ := Polynomial.X ^ 2 + 1
  have hp : p.Monic := Polynomial.monic_X_pow_add_C 1 (by norm_num)
  have hdeg : p.natDegree = 2 := Polynomial.natDegree_X_pow_add_C
  let r : AdjoinRoot p := AdjoinRoot.root p
  have hr2 : r ^ 2 + 1 = 0 := by simpa [p, r] using AdjoinRoot.eval₂_root p
  let φ₀ : AdjoinRoot p →ₐ[ℤ] AdjoinRoot p := AlgHom.id ℤ (AdjoinRoot p)
  let φ₁ : AdjoinRoot p →ₐ[ℤ] AdjoinRoot p :=
    AdjoinRoot.liftAlgHom p (Algebra.ofId ℤ (AdjoinRoot p)) (-r) (by simpa [p] using hr2)
  have hne : φ₀ ≠ φ₁ := by
    intro h
    have heq : r = -r := by simpa [φ₀, φ₁, r] using DFunLike.congr_fun h r
    have hmk : AdjoinRoot.mk p (Polynomial.C 2 * Polynomial.X) = 0 := by
      have hadd : r + r = 0 := eq_neg_iff_add_eq_zero.mp heq
      simpa [r, two_mul, ← AdjoinRoot.mk_X, ← map_add] using hadd
    refine AdjoinRoot.mk_ne_zero_of_natDegree_lt hp ?_ ?_ hmk
    · intro h0
      have h1 := congrArg (fun q ↦ q.coeff 1) h0
      simp at h1
    · rw [hdeg, Polynomial.natDegree_C_mul_X _ (by norm_num)]
      omega
  have hall : ∀ φ : AdjoinRoot p →ₐ[ℤ] AdjoinRoot p, φ = φ₀ ∨ φ = φ₁ := by
    intro φ
    let q := AdjoinRoot.modByMonicHom hp (φ r)
    have hq_deg : q.natDegree < 2 := by
      have hlt : q.degree < p.degree := by
        obtain ⟨f, hf⟩ := AdjoinRoot.mk_surjective (g := p) (φ r)
        rw [show q = AdjoinRoot.modByMonicHom hp (AdjoinRoot.mk p f) by rw [hf]]
        exact Polynomial.degree_modByMonic_lt f hp
      by_cases hq0 : q = 0
      · simp [hq0]
      · rw [Polynomial.degree_eq_natDegree hq0, Polynomial.degree_eq_natDegree hp.ne_zero,
          hdeg] at hlt
        exact WithBot.coe_lt_coe.mp hlt
    set a : ℤ := q.coeff 0
    set b : ℤ := q.coeff 1
    have hq_eq : q = Polynomial.C a + Polynomial.C b * Polynomial.X := by
      ext n
      rcases n with _ | _ | n
      · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_zero,
          Polynomial.coeff_X_zero, mul_zero, add_zero, a]
      · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_succ,
          Polynomial.coeff_X_one, mul_one, zero_add, b]
      · have hlt2 : q.natDegree < n + 2 := by omega
        have hne1 : 1 ≠ n + 1 + 1 := by omega
        simp only [Polynomial.coeff_eq_zero_of_natDegree_lt hlt2, Polynomial.coeff_add,
          Polynomial.coeff_C_mul, Polynomial.coeff_C_succ, Polynomial.coeff_X, ite_eq_right hne1,
          mul_zero, add_zero]
    have hφr : φ r = AdjoinRoot.mk p (Polynomial.C a + Polynomial.C b * Polynomial.X) := by
      rw [← hq_eq]
      exact (AdjoinRoot.mk_leftInverse hp (φ r)).symm
    have hroot : (φ r) ^ 2 + 1 = 0 := by simpa using congrArg φ hr2
    let rem : Polynomial ℤ :=
      Polynomial.C (a ^ 2 - b ^ 2 + 1) + Polynomial.C (2 * a * b) * Polynomial.X
    have hrem_mk : AdjoinRoot.mk p rem = 0 := by
      have hdiv : p ∣ (Polynomial.C a + Polynomial.C b * Polynomial.X) ^ 2 + 1 - rem :=
        ⟨Polynomial.C (b ^ 2), by
          simp only [p, rem, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
          ring⟩
      rw [← AdjoinRoot.mk_eq_mk.mpr hdiv]
      simpa [hφr, map_add, map_pow] using hroot
    have hrem0 : rem = 0 := by
      by_contra hrem_ne
      refine AdjoinRoot.mk_ne_zero_of_natDegree_lt hp hrem_ne ?_ hrem_mk
      rw [hdeg]
      have hle1 : rem.natDegree ≤ 1 := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
        rcases n with _ | _ | n
        · omega
        · omega
        · have hne1 : 1 ≠ n + 1 + 1 := by omega
          simp only [rem, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_succ,
            Polynomial.coeff_X, ite_eq_right hne1, mul_zero, add_zero]
      omega
    have hc0 : a ^ 2 - b ^ 2 + 1 = 0 := by
      have := congrArg (fun f ↦ f.coeff 0) hrem0
      simpa only [rem, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_zero,
        Polynomial.coeff_X_zero, mul_zero, add_zero, Polynomial.coeff_zero] using this
    have hc1 : 2 * a * b = 0 := by
      have := congrArg (fun f ↦ f.coeff 1) hrem0
      simpa only [rem, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_succ,
        Polynomial.coeff_X_one, mul_one, zero_add, Polynomial.coeff_zero] using this
    have ha0 : a = 0 := by
      rcases mul_eq_zero.mp hc1 with h2a | hb0
      · omega
      · rw [hb0] at hc0
        nlinarith
    rw [ha0] at hc0 hφr
    rcases sq_eq_one_iff.mp (show b ^ 2 = 1 by omega) with hb1 | hbm1
    · left
      exact AdjoinRoot.algHom_ext (by simpa [φ₀, r, hb1] using hφr)
    · right
      exact AdjoinRoot.algHom_ext (by simpa [φ₁, r, hbm1] using hφr)
  classical
  let : Fintype (AdjoinRoot p →ₐ[ℤ] AdjoinRoot p) := ⟨{φ₀, φ₁}, fun φ ↦ by simp [hall φ]⟩
  rw [Nat.card_eq_fintype_card]
  exact Finset.card_pair hne

/-- Sharpness witness for `[NoZeroDivisors B]` in `Module.Finite.finite_algHom`: although
`A := AdjoinRoot (X ^ 2 : Polynomial ℚ)` is module-finite over `ℚ` and
`B := AdjoinRoot (X ^ 2 : Polynomial (Polynomial ℚ))` is a nontrivial commutative `ℚ`-algebra,
`A →ₐ[ℚ] B` is infinite. -/
theorem infinite_algHom_X_sq_rat :
    Module.Finite ℚ (AdjoinRoot (Polynomial.X ^ 2 : Polynomial ℚ)) ∧
      Nontrivial (AdjoinRoot (Polynomial.X ^ 2 : Polynomial (Polynomial ℚ))) ∧
      Infinite (AdjoinRoot (Polynomial.X ^ 2 : Polynomial ℚ) →ₐ[ℚ]
        AdjoinRoot (Polynomial.X ^ 2 : Polynomial (Polynomial ℚ))) := by
  let pℚ : Polynomial ℚ := Polynomial.X ^ 2
  let pQX : Polynomial (Polynomial ℚ) := Polynomial.X ^ 2
  have hpQX : pQX.Monic := Polynomial.monic_X_pow 2
  have hdeg : pQX.natDegree = 2 := Polynomial.natDegree_X_pow 2
  refine ⟨(Polynomial.monic_X_pow 2).finite_adjoinRoot,
    AdjoinRoot.nontrivial pQX (by simp [pQX]), ?_⟩
  let ε : AdjoinRoot pQX := AdjoinRoot.root pQX
  have hε2 : ε ^ 2 = 0 := by simpa [pQX, ε] using AdjoinRoot.eval₂_root pQX
  let φ : ℕ → (AdjoinRoot pℚ →ₐ[ℚ] AdjoinRoot pQX) := fun n ↦
    AdjoinRoot.liftAlgHom pℚ (Algebra.ofId ℚ (AdjoinRoot pQX)) ((n : AdjoinRoot pQX) * ε)
      (by simp [pℚ, mul_pow, hε2])
  refine Infinite.of_injective φ fun m n hmn ↦ ?_
  have hroot : ((m : AdjoinRoot pQX) * ε) = ((n : AdjoinRoot pQX) * ε) := by
    simpa [φ] using DFunLike.congr_fun hmn (AdjoinRoot.root pℚ)
  let δ : Polynomial ℚ := (m : Polynomial ℚ) - (n : Polynomial ℚ)
  have hmk : AdjoinRoot.mk pQX (Polynomial.C δ * Polynomial.X) = 0 := by
    have hsub : ((m : AdjoinRoot pQX) - (n : AdjoinRoot pQX)) * ε = 0 := by
      rw [sub_mul, hroot, sub_self]
    simpa [δ, ε, ← AdjoinRoot.mk_X, ← AdjoinRoot.mk_C] using hsub
  have hδ0 : Polynomial.C δ * (Polynomial.X : Polynomial (Polynomial ℚ)) = 0 := by
    by_contra hne
    refine AdjoinRoot.mk_ne_zero_of_natDegree_lt hpQX hne ?_ hmk
    rw [hdeg]
    exact Polynomial.natDegree_mul_le.trans_lt (by simp)
  have hcoeff : δ = 0 := by simpa using congrArg (fun f ↦ f.coeff 1) hδ0
  have hrat : (m : ℚ) - (n : ℚ) = 0 := by simpa [δ] using congrArg (fun f ↦ f.coeff 0) hcoeff
  exact Nat.cast_injective (R := ℚ) (sub_eq_zero.mp hrat)

end AdjoinRoot

end PaperLib

end
