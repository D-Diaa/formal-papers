module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.Noetherian.Defs

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import TauCeti.LinearAlgebra.Finsupp.LinearCombination

/-!
# Infinite-Index Coordinate Retractions, Conical Closures, and Noetherian Prefix Spans

This module develops infinite-index coordinate retractions, direct-summand splittings, exact
characterizations of additive submonoid and subsemigroup closures, infinite-index scalar-cast
compatibility, and exact prefix-span characterizations of Noetherian modules. All results are
proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Finsupp.retractionSplitEquiv`: over a ring `R`, a coordinate retraction
  `φ : M →ₗ[R] (ι →₀ R)` sending each `x i` to `Finsupp.single i 1` induces an explicit linear
  equivalence `M ≃ₗ[R] (ι →₀ R) × LinearMap.ker φ`.

## Main results

* `PaperLib.Finsupp.comp_finsuppLinearCombination_eq_id`,
  `PaperLib.Finsupp.leftInverse_finsuppLinearCombination`,
  `PaperLib.Finsupp.surjective_of_forall_apply_eq_single`: a linear map `φ : M →ₗ[R] (ι →₀ R)`
  sending each `x i` to `Finsupp.single i 1` satisfies
  `φ ∘ₗ Finsupp.linearCombination R x = LinearMap.id`, is a left inverse of
  `Finsupp.linearCombination R x`, and is therefore surjective.
* `PaperLib.LinearIndependent.of_exists_linearMap_single`: over any semiring `R`, existence of a
  coordinate retraction `φ : M →ₗ[R] (ι →₀ R)` with `∀ i, φ (x i) = Finsupp.single i 1` implies
  `LinearIndependent R x`.
* `PaperLib.Finsupp.isCompl_span_range_ker_of_forall_eq_single`,
  `PaperLib.Finsupp.isCompl_ker_span_range_of_forall_eq_single`: over a ring `R`, a coordinate
  retraction `φ : M →ₗ[R] (ι →₀ R)` splits `M` into the direct sum of
  `Submodule.span R (Set.range x)` and `LinearMap.ker φ`.
* `PaperLib.linearIndependent_iff_exists_finsupp_retraction`: over a division ring `K`,
  `LinearIndependent K x` holds if and only if there exists `φ : V →ₗ[K] (ι →₀ K)` sending each
  `x i` to `Finsupp.single i 1`.
* `PaperLib.linearIndependent_int_const_two`, `PaperLib.not_exists_int_linearMap_two_eq_single`:
  sharpness over `ℤ` showing that `fun _ : Unit ↦ (2 : ℤ)` is `ℤ`-linearly independent yet
  admits no `ℤ`-linear coordinate retraction onto `Unit →₀ ℤ`.
* `PaperLib.AddSubmonoid.mem_closure_range_iff_exists_finsupp_nat`,
  `PaperLib.AddSubmonoid.mem_closure_range_iff_exists_nonneg_linearCombination`,
  `PaperLib.AddSubsemigroup.mem_closure_range_iff_exists_nonneg_ne_zero_linearCombination`: exact
  characterizations of `AddSubmonoid.closure (Set.range v)` and
  `AddSubsemigroup.closure (Set.range v)` via finitely supported nonnegative combinations.
* `PaperLib.Finsupp.linearCombination_mapRange_natCast`,
  `PaperLib.Finsupp.linearCombination_mapRange_intCast`: additive homomorphisms commute with
  `Finsupp.linearCombination` under `Nat.cast` and `Int.cast` on coefficients.
* `PaperLib.isNoetherian_iff_forall_exists_sum_smul_eq`,
  `PaperLib.isNoetherian_iff_forall_exists_supported_Iio_linearCombination`,
  `PaperLib.not_exists_sum_smul_eq_finsupp_single_nat_int`,
  `PaperLib.not_isNoetherian_int_finsupp_nat`: a module `M` over a semiring `R` is Noetherian if
  and only if every sequence `v : ℕ → M` has a term expressible as an `R`-linear combination of
  strictly earlier terms, together with non-Noetherian witnesses over `ℤ`.

## References

* N. Bourbaki, *Algebra. I. Chapters 1–3*, Springer-Verlag, Berlin, 1998.
* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics, vol. 189,
  Springer-Verlag, New York, 1999.

## Tags

finsupp, linear combination, coordinate retraction, direct summand, Noetherian module
-/

public section

namespace PaperLib

/-! ### 1. Infinite-index coordinate retractions and direct-summand splitting -/

section RetractionSemiring

variable {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

namespace Finsupp

/-- A linear map `φ : M →ₗ[R] (ι →₀ R)` sending each `x i` to `Finsupp.single i 1` satisfies
`φ ∘ₗ Finsupp.linearCombination R x = LinearMap.id`. -/
theorem comp_finsuppLinearCombination_eq_id {x : ι → M} {φ : M →ₗ[R] ι →₀ R}
    (hφ : ∀ i, φ (x i) = _root_.Finsupp.single i 1) :
    φ ∘ₗ _root_.Finsupp.linearCombination R x = LinearMap.id := by
  refine _root_.Finsupp.lhom_ext' fun i ↦ LinearMap.ext_ring ?_
  simp [hφ]

/-- A linear map `φ : M →ₗ[R] (ι →₀ R)` sending each `x i` to `Finsupp.single i 1` is a left
inverse of `Finsupp.linearCombination R x`. -/
theorem leftInverse_finsuppLinearCombination {x : ι → M} {φ : M →ₗ[R] ι →₀ R}
    (hφ : ∀ i, φ (x i) = _root_.Finsupp.single i 1) :
    Function.LeftInverse φ (_root_.Finsupp.linearCombination R x) := fun c ↦
  congr($(comp_finsuppLinearCombination_eq_id hφ) c)

/-- A linear map `φ : M →ₗ[R] (ι →₀ R)` sending each member of `x : ι → M` to the corresponding
standard basis vector `Finsupp.single i 1` is surjective. -/
theorem surjective_of_forall_apply_eq_single {x : ι → M} {φ : M →ₗ[R] ι →₀ R}
    (hφ : ∀ i, φ (x i) = _root_.Finsupp.single i 1) :
    Function.Surjective φ :=
  (leftInverse_finsuppLinearCombination hφ).surjective

end Finsupp

/-- Over any semiring `R`, if there exists an `R`-linear map `φ : M →ₗ[R] (ι →₀ R)` sending each
`x i` to `Finsupp.single i 1`, then the family `x` is `R`-linearly independent. -/
theorem LinearIndependent.of_exists_linearMap_single {x : ι → M}
    (h : ∃ φ : M →ₗ[R] ι →₀ R, ∀ i, φ (x i) = _root_.Finsupp.single i 1) :
    LinearIndependent R x := by
  rcases h with ⟨φ, hφ⟩
  exact (Finsupp.leftInverse_finsuppLinearCombination hφ).injective

end RetractionSemiring

section RetractionRing

variable {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

namespace Finsupp

private lemma sub_finsuppLinearCombination_mem_ker {x : ι → M} {φ : M →ₗ[R] ι →₀ R}
    (hφ : ∀ i, φ (x i) = _root_.Finsupp.single i 1) (m : M) :
    m - _root_.Finsupp.linearCombination R x (φ m) ∈ LinearMap.ker φ := by
  rw [LinearMap.mem_ker, map_sub, leftInverse_finsuppLinearCombination hφ (φ m), sub_self]

/-- Over a ring `R`, a coordinate retraction `φ : M →ₗ[R] (ι →₀ R)` satisfying
`∀ i, φ (x i) = Finsupp.single i 1` exhibits `Submodule.span R (Set.range x)` and `LinearMap.ker φ`
as complementary submodules of `M`. -/
theorem isCompl_span_range_ker_of_forall_eq_single {x : ι → M} {φ : M →ₗ[R] ι →₀ R}
    (hφ : ∀ i, φ (x i) = _root_.Finsupp.single i 1) :
    IsCompl (Submodule.span R (Set.range x)) (LinearMap.ker φ) := by
  rw [isCompl_iff]
  constructor
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    rintro m ⟨hm_span, hm_ker⟩
    rw [← _root_.Finsupp.range_linearCombination] at hm_span
    rcases LinearMap.mem_range.mp hm_span with ⟨c, rfl⟩
    have hc : c = 0 := by
      rw [← leftInverse_finsuppLinearCombination hφ c]
      exact LinearMap.mem_ker.mp hm_ker
    simp [hc]
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro m
    have h1 : _root_.Finsupp.linearCombination R x (φ m) ∈ Submodule.span R (Set.range x) := by
      rw [← _root_.Finsupp.range_linearCombination]
      exact LinearMap.mem_range_self _ _
    have h2 : m - _root_.Finsupp.linearCombination R x (φ m) ∈ LinearMap.ker φ :=
      sub_finsuppLinearCombination_mem_ker hφ m
    simpa only [add_sub_cancel] using Submodule.add_mem_sup h1 h2

/-- Symmetric form of `PaperLib.Finsupp.isCompl_span_range_ker_of_forall_eq_single`:
`LinearMap.ker φ` and `Submodule.span R (Set.range x)` are complementary submodules of `M`. -/
theorem isCompl_ker_span_range_of_forall_eq_single {x : ι → M} {φ : M →ₗ[R] ι →₀ R}
    (hφ : ∀ i, φ (x i) = _root_.Finsupp.single i 1) :
    IsCompl (LinearMap.ker φ) (Submodule.span R (Set.range x)) :=
  (isCompl_span_range_ker_of_forall_eq_single hφ).symm

/-- Explicit direct-summand splitting isomorphism `M ≃ₗ[R] (ι →₀ R) × LinearMap.ker φ` induced by a
coordinate retraction `φ : M →ₗ[R] (ι →₀ R)` satisfying `∀ i, φ (x i) = Finsupp.single i 1`. -/
noncomputable def retractionSplitEquiv (x : ι → M) (φ : M →ₗ[R] ι →₀ R)
    (hφ : ∀ i, φ (x i) = _root_.Finsupp.single i 1) :
    M ≃ₗ[R] (ι →₀ R) × LinearMap.ker φ where
  toFun m := (φ m, ⟨m - _root_.Finsupp.linearCombination R x (φ m),
    sub_finsuppLinearCombination_mem_ker hφ m⟩)
  map_add' m₁ m₂ := by
    refine Prod.ext (map_add φ m₁ m₂) (Subtype.ext ?_)
    change m₁ + m₂ - _root_.Finsupp.linearCombination R x (φ (m₁ + m₂)) =
      (m₁ - _root_.Finsupp.linearCombination R x (φ m₁)) +
        (m₂ - _root_.Finsupp.linearCombination R x (φ m₂))
    rw [map_add, map_add]
    abel
  map_smul' r m := by
    refine Prod.ext (map_smul φ r m) (Subtype.ext ?_)
    simp [smul_sub]
  invFun p := _root_.Finsupp.linearCombination R x p.1 + p.2.1
  left_inv m := add_sub_cancel (_root_.Finsupp.linearCombination R x (φ m)) m
  right_inv := by
    rintro ⟨c, k, hk⟩
    have hφk : φ k = 0 := LinearMap.mem_ker.mp hk
    have hφsum : φ (_root_.Finsupp.linearCombination R x c + k) = c := by
      rw [map_add, leftInverse_finsuppLinearCombination hφ c, hφk, add_zero]
    refine Prod.ext hφsum (Subtype.ext ?_)
    simp [hφsum]

/-- The first coordinate of `PaperLib.Finsupp.retractionSplitEquiv x φ hφ m` is `φ m`. -/
@[simp, grind =]
theorem retractionSplitEquiv_apply_fst (x : ι → M) (φ : M →ₗ[R] ι →₀ R)
    (hφ : ∀ i, φ (x i) = _root_.Finsupp.single i 1) (m : M) :
    (retractionSplitEquiv x φ hφ m).1 = φ m := by
  rfl

/-- The coerced second coordinate of `PaperLib.Finsupp.retractionSplitEquiv x φ hφ m` in `M` is
`m - Finsupp.linearCombination R x (φ m)`. -/
@[simp, grind =]
theorem retractionSplitEquiv_apply_coe_snd (x : ι → M) (φ : M →ₗ[R] ι →₀ R)
    (hφ : ∀ i, φ (x i) = _root_.Finsupp.single i 1) (m : M) :
    ((retractionSplitEquiv x φ hφ m).2 : M) =
      m - _root_.Finsupp.linearCombination R x (φ m) := by
  rfl

/-- Evaluating `(PaperLib.Finsupp.retractionSplitEquiv x φ hφ).symm` on `p` yields
`Finsupp.linearCombination R x p.1 + p.2`. -/
@[simp, grind =]
theorem retractionSplitEquiv_symm_apply (x : ι → M) (φ : M →ₗ[R] ι →₀ R)
    (hφ : ∀ i, φ (x i) = _root_.Finsupp.single i 1) (p : (ι →₀ R) × LinearMap.ker φ) :
    (retractionSplitEquiv x φ hφ).symm p = _root_.Finsupp.linearCombination R x p.1 + p.2.1 := by
  rfl

/-- `PaperLib.Finsupp.retractionSplitEquiv x φ hφ` maps each generator `x i` to
`(Finsupp.single i 1, 0)`. -/
theorem retractionSplitEquiv_apply_generator (x : ι → M) (φ : M →ₗ[R] ι →₀ R)
    (hφ : ∀ i, φ (x i) = _root_.Finsupp.single i 1) (i : ι) :
    retractionSplitEquiv x φ hφ (x i) = (_root_.Finsupp.single i 1, 0) := by
  refine Prod.ext (hφ i) (Subtype.ext ?_)
  simp [hφ i]

/-- `PaperLib.Finsupp.retractionSplitEquiv x φ hφ` maps every `k ∈ LinearMap.ker φ` to `(0, k)`. -/
@[simp, grind =]
theorem retractionSplitEquiv_apply_of_mem_ker (x : ι → M) (φ : M →ₗ[R] ι →₀ R)
    (hφ : ∀ i, φ (x i) = _root_.Finsupp.single i 1) (k : LinearMap.ker φ) :
    retractionSplitEquiv x φ hφ k = (0, k) := by
  have hk : φ k = 0 := LinearMap.mem_ker.mp k.2
  refine Prod.ext hk (Subtype.ext ?_)
  simp [hk]

end Finsupp

end RetractionRing

/-! ### 2. Division-ring characterization and integral sharpness counterexample -/

section DivisionRingCharacterization

variable {ι K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- Over a division ring `K`, a family `x : ι → V` is linearly independent if and only if there
exists a `K`-linear coordinate retraction `φ : V →ₗ[K] (ι →₀ K)` sending each `x i` to
`Finsupp.single i 1`. -/
theorem linearIndependent_iff_exists_finsupp_retraction {x : ι → V} :
    LinearIndependent K x ↔
      ∃ φ : V →ₗ[K] ι →₀ K, ∀ i, φ (x i) = _root_.Finsupp.single i 1 := by
  refine ⟨fun hx ↦ ?_, LinearIndependent.of_exists_linearMap_single⟩
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (Submodule.span K (Set.range x))
  refine ⟨(Module.Basis.span hx).repr.toLinearMap ∘ₗ
    (Submodule.span K (Set.range x)).projectionOnto W hW, fun i ↦ ?_⟩
  have hmem : x i ∈ Submodule.span K (Set.range x) :=
    Submodule.subset_span (Set.mem_range_self i)
  rw [LinearMap.comp_apply, Submodule.projectionOnto_apply_of_mem_left hW hmem,
    LinearEquiv.coe_toLinearMap, Module.Basis.span_repr_eq_single hx i hmem]

end DivisionRingCharacterization

section RetractionSharpness

/-- Sharpness witness over `ℤ`: the one-element family `fun _ : Unit ↦ (2 : ℤ)` is `ℤ`-linearly
independent because `ℤ` is torsion-free and `2 ≠ 0`. -/
theorem linearIndependent_int_const_two : LinearIndependent ℤ (fun _ : Unit ↦ (2 : ℤ)) := by
  rw [linearIndependent_unique_iff]
  decide

/-- Sharpness counterexample over `ℤ`: no `ℤ`-linear map `φ : ℤ →ₗ[ℤ] (Unit →₀ ℤ)` can send `2` to
`Finsupp.single () 1`, because `φ 2 = 2 • φ 1` has even coordinate at `()`. Thus the converse of
`PaperLib.LinearIndependent.of_exists_linearMap_single` fails over general commutative domains. -/
theorem not_exists_int_linearMap_two_eq_single :
    ¬ ∃ φ : ℤ →ₗ[ℤ] Unit →₀ ℤ, φ 2 = _root_.Finsupp.single () 1 := by
  rintro ⟨φ, hφ⟩
  have h2 : φ ((1 : ℤ) + 1) () = 1 := by
    have h11 : (1 : ℤ) + 1 = 2 := rfl
    rw [h11, hφ, _root_.Finsupp.single_eq_same]
  rw [LinearMap.map_add, _root_.Finsupp.add_apply] at h2
  omega

private theorem exists_finsupp_retraction_rat_fin_two :
    Nontrivial (Fin 2 → ℚ) ∧
      ∃ x : Fin 2 → Fin 2 → ℚ, LinearIndependent ℚ x ∧
        ∃ φ : (Fin 2 → ℚ) →ₗ[ℚ] Fin 2 →₀ ℚ, ∀ i, φ (x i) = _root_.Finsupp.single i 1 := by
  let x : Fin 2 → Fin 2 → ℚ := fun i j ↦ if i = j then ((i.1 : ℚ) + 2) else 0
  refine ⟨inferInstance, x, ?_⟩
  have hli : LinearIndependent ℚ x := by
    rw [Fintype.linearIndependent_iffₛ]
    intro g₁ g₂ hsum i
    have hi := congrFun hsum i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, x, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hi
    have hpos : ((i.1 : ℚ) + 2) ≠ 0 := by positivity
    exact mul_right_cancel₀ hpos hi
  exact ⟨hli, linearIndependent_iff_exists_finsupp_retraction.mp hli⟩

end RetractionSharpness

/-! ### 3. Finitely supported conical closures and infinite-index scalar casts -/

section ConicalClosures

namespace AddSubmonoid

/-- In any additive commutative monoid `M`, an element `x` belongs to the additive submonoid
generated by `Set.range v` if and only if `x` is a finitely supported `ℕ`-linear combination of
`v`. -/
theorem mem_closure_range_iff_exists_finsupp_nat {ι M : Type*} [AddCommMonoid M]
    {v : ι → M} {x : M} :
    x ∈ _root_.AddSubmonoid.closure (Set.range v) ↔
      ∃ c : ι →₀ ℕ, _root_.Finsupp.linearCombination ℕ v c = x := by
  rw [← Submodule.span_nat_eq_addSubmonoidClosure, Submodule.mem_toAddSubmonoid,
    _root_.Finsupp.mem_span_range_iff_exists_finsupp]
  simp only [_root_.Finsupp.linearCombination_apply]

/-- In any additive commutative group `M`, an element `x` belongs to `AddSubmonoid.closure
(Set.range v)` if and only if `x` is a finitely supported `ℤ`-linear combination of `v` with
nonnegative integer coefficients. -/
theorem mem_closure_range_iff_exists_nonneg_linearCombination {ι M : Type*}
    [AddCommGroup M] {v : ι → M} {x : M} :
    x ∈ _root_.AddSubmonoid.closure (Set.range v) ↔
      ∃ n : ι →₀ ℤ, (∀ j, 0 ≤ n j) ∧ _root_.Finsupp.linearCombination ℤ v n = x := by
  rw [mem_closure_range_iff_exists_finsupp_nat]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c.mapRange Nat.cast Nat.cast_zero, fun j ↦ ?_, ?_⟩
    · rw [_root_.Finsupp.mapRange_apply]
      exact Nat.cast_nonneg (c j)
    · simp [_root_.Finsupp.linearCombination_apply, _root_.Finsupp.sum_mapRange_index]
  · rintro ⟨n, hn, rfl⟩
    refine ⟨n.mapRange Int.toNat rfl, ?_⟩
    rw [_root_.Finsupp.linearCombination_apply, _root_.Finsupp.linearCombination_apply,
      _root_.Finsupp.sum_mapRange_index (by simp)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (n j).toNat • v j = n j • v j
    rw [← natCast_zsmul, Int.toNat_of_nonneg (hn j)]

end AddSubmonoid

private lemma add_nsmul_mem_addSubsemigroup_closure {ι M : Type*} [AddCommMonoid M] {v : ι → M}
    {y : M} (hy : y ∈ _root_.AddSubsemigroup.closure (Set.range v)) (j : ι) :
    ∀ a : ℕ, y + a • v j ∈ _root_.AddSubsemigroup.closure (Set.range v)
  | 0 => by simpa using hy
  | a + 1 => by
      rw [succ_nsmul, ← add_assoc]
      exact _root_.AddSubsemigroup.add_mem _
        (add_nsmul_mem_addSubsemigroup_closure hy j a)
        (_root_.AddSubsemigroup.subset_closure (Set.mem_range_self j))

namespace AddSubsemigroup

/-- In any additive commutative group `M`, an element `x` belongs to `AddSubsemigroup.closure
(Set.range v)` if and only if `x` is a nonzero finitely supported `ℤ`-linear combination of `v`
with nonnegative integer coefficients. -/
theorem mem_closure_range_iff_exists_nonneg_ne_zero_linearCombination
    {ι M : Type*} [AddCommGroup M] {v : ι → M} {x : M} :
    x ∈ _root_.AddSubsemigroup.closure (Set.range v) ↔
      ∃ n : ι →₀ ℤ, n ≠ 0 ∧ (∀ j, 0 ≤ n j) ∧ _root_.Finsupp.linearCombination ℤ v n = x := by
  classical
  constructor
  · intro hx
    induction hx using _root_.AddSubsemigroup.closure_induction with
    | mem _ hx =>
      rcases hx with ⟨i, rfl⟩
      refine ⟨_root_.Finsupp.single i 1, _root_.Finsupp.single_ne_zero.mpr one_ne_zero,
        fun j ↦ ?_, by rw [_root_.Finsupp.linearCombination_single, one_smul]⟩
      rw [_root_.Finsupp.single_apply]
      split_ifs <;> omega
    | add _ _ _ _ ihx ihy =>
      rcases ihx with ⟨n₁, hn₁_ne, hn₁_nonneg, rfl⟩
      rcases ihy with ⟨n₂, _, hn₂_nonneg, rfl⟩
      refine ⟨n₁ + n₂, ?_, fun j ↦ add_nonneg (hn₁_nonneg j) (hn₂_nonneg j), map_add _ _ _⟩
      intro hsum
      apply hn₁_ne
      ext j
      have hj : n₁ j + n₂ j = 0 := by
        simpa using congrArg (fun f : ι →₀ ℤ ↦ f j) hsum
      have h1 := hn₁_nonneg j
      have h2 := hn₂_nonneg j
      change n₁ j = 0
      omega
  · rintro ⟨n, hn_ne, hn_nonneg, rfl⟩
    obtain ⟨i, hi⟩ := _root_.Finsupp.support_nonempty_iff.mpr hn_ne
    have hni_ne : n i ≠ 0 := _root_.Finsupp.mem_support_iff.mp hi
    have hni_nonneg : 0 ≤ n i := hn_nonneg i
    have hni_pos : 1 ≤ n i := by omega
    let r : ι →₀ ℤ := n - _root_.Finsupp.single i 1
    have hr_nonneg : ∀ j, 0 ≤ r j := by
      intro j
      change 0 ≤ n j - _root_.Finsupp.single i 1 j
      rw [_root_.Finsupp.single_apply]
      split_ifs with hij
      · subst hij
        omega
      · simp [hn_nonneg j]
    have hsplit : n = _root_.Finsupp.single i 1 + r := by
      ext j
      change n j = _root_.Finsupp.single i 1 j + (n j - _root_.Finsupp.single i 1 j)
      omega
    rw [hsplit, map_add, _root_.Finsupp.linearCombination_single, one_smul]
    have hvi : v i ∈ _root_.AddSubsemigroup.closure (Set.range v) :=
      _root_.AddSubsemigroup.subset_closure (Set.mem_range_self i)
    let c : ι →₀ ℕ := r.mapRange Int.toNat rfl
    have hc_eq :
        _root_.Finsupp.linearCombination ℕ v c = _root_.Finsupp.linearCombination ℤ v r := by
      rw [_root_.Finsupp.linearCombination_apply, _root_.Finsupp.linearCombination_apply,
        _root_.Finsupp.sum_mapRange_index (by simp)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (r j).toNat • v j = r j • v j
      rw [← natCast_zsmul, Int.toNat_of_nonneg (hr_nonneg j)]
    rw [← hc_eq]
    have hmem :
        ∀ d : ι →₀ ℕ,
          v i + _root_.Finsupp.linearCombination ℕ v d ∈
            _root_.AddSubsemigroup.closure (Set.range v) := by
      intro d
      induction d using _root_.Finsupp.induction with
      | zero => simpa using hvi
      | single_add j a d' _ _ ih =>
        have hstep :
            v i + _root_.Finsupp.linearCombination ℕ v (_root_.Finsupp.single j a + d') =
              (v i + _root_.Finsupp.linearCombination ℕ v d') + a • v j := by
          rw [map_add, _root_.Finsupp.linearCombination_single]
          abel
        rw [hstep]
        exact add_nsmul_mem_addSubsemigroup_closure ih j a
    exact hmem c

end AddSubsemigroup

end ConicalClosures

section ScalarCasts

namespace Finsupp

/-- Infinite-index `ℕ`-cast compatibility for `Finsupp.linearCombination`: an additive map
`f : N →+ M` into an `R`-module over a semiring `R` sends `Finsupp.linearCombination ℕ u k` to the
`R`-linear combination of `f ∘ u` with coefficients `k.mapRange Nat.cast Nat.cast_zero`. -/
theorem linearCombination_mapRange_natCast {ι R N M : Type*} [Semiring R] [AddCommMonoid N]
    [AddCommMonoid M] [Module R M] (f : N →+ M) (u : ι → N) (k : ι →₀ ℕ) :
    _root_.Finsupp.linearCombination R (fun j ↦ f (u j)) (k.mapRange Nat.cast Nat.cast_zero) =
      f (_root_.Finsupp.linearCombination ℕ u k) := by
  rw [_root_.Finsupp.linearCombination_apply, _root_.Finsupp.linearCombination_apply,
    _root_.Finsupp.sum_mapRange_index (by simp), _root_.Finsupp.sum, _root_.Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.cast_smul_eq_nsmul, map_nsmul]

/-- Infinite-index `ℤ`-cast compatibility for `Finsupp.linearCombination`, generalizing
`Fintype.linearCombination_intCast` from finite index types to arbitrary `ι`: an additive map
`f : N →+ M` into an `R`-module over a ring `R` sends `Finsupp.linearCombination ℤ u k` to the
`R`-linear combination of `f ∘ u` with coefficients `k.mapRange Int.cast Int.cast_zero`. -/
theorem linearCombination_mapRange_intCast {ι R N M : Type*} [Ring R] [AddCommGroup N]
    [AddCommGroup M] [Module R M] (f : N →+ M) (u : ι → N) (k : ι →₀ ℤ) :
    _root_.Finsupp.linearCombination R (fun j ↦ f (u j)) (k.mapRange Int.cast Int.cast_zero) =
      f (_root_.Finsupp.linearCombination ℤ u k) := by
  rw [_root_.Finsupp.linearCombination_apply, _root_.Finsupp.linearCombination_apply,
    _root_.Finsupp.sum_mapRange_index (by simp), _root_.Finsupp.sum, _root_.Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Int.cast_smul_eq_zsmul, map_zsmul]

end Finsupp

end ScalarCasts

/-! ### 4. Exact prefix linear-combination characterization of Noetherian modules -/

section NoetherianPrefix

section Semiring

variable (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M]

/-- If some submodule of `M` fails to be finitely generated, we can build a sequence whose `n`-th
term avoids the span of the first `n` terms; contrapositively, a module `M` over any semiring `R`
is Noetherian if and only if every sequence `v : ℕ → M` has some term `v n` expressible as a finite
`R`-linear combination `∑ i : Fin n, c i • v i` of its strict predecessors. This upgrades
`TauCeti.exists_sum_smul_eq_of_isNoetherian` to an exact equivalence. -/
theorem isNoetherian_iff_forall_exists_sum_smul_eq :
    IsNoetherian R M ↔ ∀ v : ℕ → M, ∃ (n : ℕ) (c : Fin n → R), ∑ i : Fin n, c i • v i = v n := by
  refine ⟨fun _ v ↦ _root_.TauCeti.exists_sum_smul_eq_of_isNoetherian R v, fun h ↦ ?_⟩
  rw [isNoetherian_def]
  intro N
  by_contra hNFG
  classical
  have hex : ∀ S : Finset M, (S : Set M) ⊆ (N : Set M) →
      ∃ x ∈ N, x ∉ Submodule.span R (S : Set M) := by
    intro S hSN
    by_contra hcov
    push Not at hcov
    apply hNFG
    refine ⟨S, le_antisymm (Submodule.span_le.mpr hSN) ?_⟩
    intro x hx
    exact hcov x hx
  let step : {S : Finset M // (S : Set M) ⊆ (N : Set M)} →
      {S : Finset M // (S : Set M) ⊆ (N : Set M)} :=
    fun S ↦
      let x := (hex S.1 S.2).choose
      have hxN : x ∈ N := (hex S.1 S.2).choose_spec.1
      ⟨insert x S.1, by
        rw [Finset.coe_insert]
        exact Set.insert_subset hxN S.2⟩
  let seqSet : ℕ → {S : Finset M // (S : Set M) ⊆ (N : Set M)} :=
    Nat.rec ⟨∅, by simp⟩ (fun _ S ↦ step S)
  let v : ℕ → M := fun k ↦ (hex (seqSet k).1 (seqSet k).2).choose
  have hv_notMem : ∀ k, v k ∉ Submodule.span R ((seqSet k).1 : Set M) :=
    fun k ↦ (hex (seqSet k).1 (seqSet k).2).choose_spec.2
  have hseq_succ : ∀ k, (seqSet (k + 1)).1 = insert (v k) (seqSet k).1 := fun _ ↦ rfl
  have hv_mem_seq : ∀ i n, i < n → v i ∈ (seqSet n).1 := by
    intro i n hin
    induction hin with
    | refl =>
      rw [hseq_succ]
      exact Finset.mem_insert_self _ _
    | step _ ih =>
      rw [hseq_succ]
      exact Finset.mem_insert_of_mem ih
  obtain ⟨n, c, hc⟩ := h v
  apply hv_notMem n
  rw [← hc]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (c i) ?_
  exact Submodule.subset_span (hv_mem_seq i.1 n i.2)

/-- Equivalent finitely-supported prefix characterization of Noetherian modules over any semiring
`R`: `IsNoetherian R M` holds if and only if every sequence `v : ℕ → M` admits an index `n : ℕ`
and coefficients `c ∈ Finsupp.supported R R (Set.Iio n)` such that
`Finsupp.linearCombination R v c = v n`. -/
theorem isNoetherian_iff_forall_exists_supported_Iio_linearCombination :
    IsNoetherian R M ↔
      ∀ v : ℕ → M, ∃ (n : ℕ) (c : ℕ →₀ R),
        c ∈ _root_.Finsupp.supported R R (Set.Iio n) ∧
          _root_.Finsupp.linearCombination R v c = v n := by
  rw [isNoetherian_iff_forall_exists_sum_smul_eq]
  refine forall_congr' fun v ↦ exists_congr fun n ↦ ?_
  have hrange : (Set.range fun i : Fin n ↦ v i) = v '' Set.Iio n := by
    ext x
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, i.2, hi⟩, fun ⟨i, hi, hix⟩ ↦ ⟨⟨i, hi⟩, hix⟩⟩
  rw [← Submodule.mem_span_range_iff_exists_fun, hrange,
    _root_.Finsupp.mem_span_image_iff_linearCombination]

end Semiring

section NoetherianWitnesses

private theorem isNoetherian_int_fin_two :
    Nontrivial (Fin 2 → ℤ) ∧ IsNoetherian ℤ (Fin 2 → ℤ) :=
  ⟨inferInstance, inferInstance⟩

/-- Concrete negative witness in `ℕ →₀ ℤ`: the standard basis sequence `k ↦ Finsupp.single k 1` has
no term expressible as a `ℤ`-linear combination of strictly earlier standard basis vectors. -/
theorem not_exists_sum_smul_eq_finsupp_single_nat_int :
    ¬ ∃ (n : ℕ) (c : Fin n → ℤ),
      ∑ i : Fin n, c i • _root_.Finsupp.single (i : ℕ) (1 : ℤ) =
        _root_.Finsupp.single n (1 : ℤ) := by
  rintro ⟨n, c, hc⟩
  let evalAtN : (ℕ →₀ ℤ) →+ ℤ :=
    { toFun := fun f ↦ f n
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hn :
      evalAtN (∑ i : Fin n, c i • _root_.Finsupp.single (i : ℕ) (1 : ℤ)) = 1 := by
    rw [hc]
    exact _root_.Finsupp.single_eq_same
  rw [map_sum] at hn
  have hzero :
      ∑ i : Fin n, evalAtN (c i • _root_.Finsupp.single (i : ℕ) (1 : ℤ)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    change (c i • _root_.Finsupp.single (i : ℕ) (1 : ℤ)) n = 0
    rw [_root_.Finsupp.smul_apply, _root_.Finsupp.single_eq_of_ne (Nat.ne_of_lt i.2).symm,
      smul_zero]
  omega

/-- Concrete negative witness on `ℕ →₀ ℤ`: the countable free `ℤ`-module `ℕ →₀ ℤ` is not
Noetherian over `ℤ`. -/
theorem not_isNoetherian_int_finsupp_nat :
    ¬ IsNoetherian ℤ (ℕ →₀ ℤ) := by
  intro hN
  exact not_exists_sum_smul_eq_finsupp_single_nat_int
    ((isNoetherian_iff_forall_exists_sum_smul_eq ℤ (ℕ →₀ ℤ)).mp hN
      (fun k ↦ _root_.Finsupp.single k (1 : ℤ)))

end NoetherianWitnesses

end NoetherianPrefix

end PaperLib
