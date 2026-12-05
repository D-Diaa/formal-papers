module

public import PaperLib.Algebra.Order.DimensionGroup
public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.Data.DFinsupp.Order

/-!
# Riesz Decomposition, Interpolation, and Riesz Homomorphisms

This module (`PaperLib.Algebra.VectorLattice.RieszDecomposition`) develops the Riesz decomposition
property (`PaperLib.HasRieszDecomposition`), finite-set Riesz interpolation for
`Order.HasRieszInterpolation` (from `PaperLib.Algebra.Order.DimensionGroup`), their permanence and
finite-sum / finite-set extensions, the three-way equivalence with nonnegative `2 × 2` refinement on
ordered abelian groups together with the salient pyramid-cone counterexample
(`PaperLib.PyramidSpace`), and unbundled/bundled Riesz homomorphisms
(`PaperLib.LinearMap.IsRieszHom`, `PaperLib.RieszHom`) with their five-way characterization and
solid kernels.

## Main definitions

- `PaperLib.HasRieszDecomposition`: typeclass for the Riesz decomposition property on an additive
  commutative monoid with `≤`.
- `PaperLib.PyramidSpace`: `ℝ³` ordered by the four-ray pyramid cone `|x₀| + |x₁| ≤ x₂`, together
  with `PaperLib.PyramidSpace.mk3` and its ordered real vector space structure.
- `PaperLib.LinearMap.IsRieszHom`: unbundled predicate for binary-join-preserving linear maps, and
  `PaperLib.LinearMap.IsRieszHom.toPositiveLinearMap`.
- `PaperLib.RieszHom`: bundled `R`-linear Riesz homomorphisms, with
  `PaperLib.RieszHom.ofIsRieszHom`, `PaperLib.RieszHom.id`, `PaperLib.RieszHom.comp`, and
  `PaperLib.RieszHom.toPositiveLinearMap`.
- `PaperLib.prodAddPositiveLinearMap`: the positive linear functional `(x, y) ↦ x + y` on `ℝ × ℝ`.

## Main results

- `PaperLib.hasRieszDecomposition_iff`, `PaperLib.HasRieszDecomposition.Icc_zero_add`
- `PaperLib.HasRieszDecomposition.instOfLatticeGroup`,
  `PaperLib.HasRieszDecomposition.instOfLinearCanonicallyOrderedAdd`,
  `PaperLib.Prod.instHasRieszDecomposition`, `PaperLib.Pi.instHasRieszDecomposition`,
  `PaperLib.Finsupp.instHasRieszDecomposition`, `PaperLib.DFinsupp.instHasRieszDecomposition`,
  `PaperLib.HasRieszDecomposition.of_addOrderIso`, `PaperLib.AddEquiv.hasRieszDecomposition_iff`,
  `PaperLib.HasRieszDecomposition.exists_finset_sum_decomp`,
  `PaperLib.Order.HasRieszInterpolation.exists_finset_interp`
- `PaperLib.tfae_hasRieszDecomposition`,
  `PaperLib.hasRieszDecomposition_iff_hasRieszInterpolation`,
  `PaperLib.hasRieszDecomposition_iff_two_by_two_refinement`,
  `PaperLib.not_hasRieszDecomposition_pyramidSpace`,
  `PaperLib.not_hasRieszInterpolation_pyramidSpace`
- `PaperLib.LinearMap.tfae_isRieszHom`, `PaperLib.LinearMap.isRieszHom_iff_map_inf`,
  `PaperLib.LinearMap.isRieszHom_iff_map_posPart`, `PaperLib.LinearMap.isRieszHom_iff_map_abs`,
  `PaperLib.LinearMap.isRieszHom_iff_inf_posPart_negPart_eq_zero`,
  `PaperLib.LinearMap.IsRieszHom.map_negPart`,
  `PaperLib.LinearMap.IsRieszHom.map_inf_eq_zero_of_inf_eq_zero`,
  `PaperLib.LinearMap.IsRieszHom.isSolid_ker`, `PaperLib.RieszHom.isSolid_ker`,
  `PaperLib.LinearMap.isRieszHom_fst`, `PaperLib.not_isRieszHom_prodAddPositiveLinearMap`,
  `PaperLib.not_isSolid_ker_prodAddPositiveLinearMap`

## References

- K. R. Goodearl, *Partially Ordered Abelian Groups with Interpolation*, Mathematical Surveys and
  Monographs, vol. 20, American Mathematical Society, 2010 (DOI: `10.1090/surv/020`).
- C. D. Aliprantis and O. Burkinshaw, *Positive Operators*, Springer Netherlands, 2006
  (DOI: `10.1007/978-1-4020-5008-4`).
- G. Birkhoff, *Lattice-Ordered groups*, Ann. of Math. (2) **43** (1942), 298–331
  (DOI: `10.2307/1968871`).
-/

public section

namespace PaperLib

/-! ### Section 1: Riesz Decomposition and Riesz Interpolation -/

/-- An additive commutative monoid `M` equipped with `≤` satisfies the *Riesz decomposition
property* if whenever `0 ≤ u`, `0 ≤ x`, `0 ≤ y`, and `u ≤ x + y`, there exist `u₁, u₂ : M` with
`0 ≤ u₁ ≤ x`, `0 ≤ u₂ ≤ y`, and `u = u₁ + u₂`. -/
class HasRieszDecomposition (M : Type*) [AddCommMonoid M] [LE M] : Prop where
  /-- Every `0 ≤ u ≤ x + y` (`0 ≤ x, y`) splits as `u = u₁ + u₂` with `0 ≤ u₁ ≤ x`, `0 ≤ u₂ ≤ y`. -/
  exists_decomp : ∀ ⦃u x y : M⦄, 0 ≤ u → 0 ≤ x → 0 ≤ y → u ≤ x + y →
    ∃ u₁ u₂ : M, 0 ≤ u₁ ∧ u₁ ≤ x ∧ 0 ≤ u₂ ∧ u₂ ≤ y ∧ u = u₁ + u₂

/-- Explicit equivalence unfolding the `HasRieszDecomposition` typeclass condition. -/
theorem hasRieszDecomposition_iff (M : Type*) [AddCommMonoid M] [LE M] :
    HasRieszDecomposition M ↔ ∀ ⦃u x y : M⦄, 0 ≤ u → 0 ≤ x → 0 ≤ y → u ≤ x + y →
      ∃ u₁ u₂ : M, 0 ≤ u₁ ∧ u₁ ≤ x ∧ 0 ≤ u₂ ∧ u₂ ≤ y ∧ u = u₁ + u₂ :=
  ⟨fun h ↦ h.exists_decomp, fun h ↦ ⟨h⟩⟩

open scoped Pointwise in
/-- In a preordered additive commutative monoid with monotone translations satisfying
`HasRieszDecomposition`, the order interval `[0, x + y]` of two nonnegative elements splits as the
pointwise Minkowski sum `[0, x] + [0, y]`. -/
theorem HasRieszDecomposition.Icc_zero_add {M : Type*} [AddCommMonoid M] [Preorder M]
    [AddLeftMono M] [AddRightMono M] [HasRieszDecomposition M] {x y : M}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Set.Icc 0 (x + y) = Set.Icc 0 x + Set.Icc 0 y := by
  refine Set.Subset.antisymm (fun u ⟨hu0, huxy⟩ ↦ ?_) ?_
  · obtain ⟨u₁, u₂, hu₁0, hu₁x, hu₂0, hu₂y, rfl⟩ := exists_decomp hu0 hx hy huxy
    exact ⟨u₁, ⟨hu₁0, hu₁x⟩, u₂, ⟨hu₂0, hu₂y⟩, rfl⟩
  · simpa only [zero_add] using Set.Icc_add_Icc_subset (0 : M) x 0 y

/-! ### Section 2: Permanence, Finite-Sum Decomposition, and Finite-Set Interpolation -/

namespace HasRieszDecomposition

/-- Every lattice-ordered abelian group satisfies `HasRieszDecomposition` via `u₁ = u ⊓ x`. -/
@[expose] instance instOfLatticeGroup {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] : HasRieszDecomposition G where
  exists_decomp {u x y} hu hx hy huxy := by
    refine ⟨u ⊓ x, u - (u ⊓ x), le_inf hu hx, inf_le_right, sub_nonneg.mpr inf_le_left, ?_,
      (add_sub_cancel _ _).symm⟩
    have hsub : u - (u ⊓ x) = 0 ⊔ (u - x) := by rw [sub_inf, sub_self]
    exact hsub ▸ sup_le hy (sub_le_iff_le_add'.mpr huxy)

/-- Every linearly ordered cancellative canonically ordered additive commutative monoid (such as
`ℕ` or `ℝ≥0`) satisfies `HasRieszDecomposition`. -/
@[expose] instance instOfLinearCanonicallyOrderedAdd {M : Type*} [AddCommMonoid M]
    [LinearOrder M] [CanonicallyOrderedAdd M] [IsOrderedCancelAddMonoid M] :
    HasRieszDecomposition M where
  exists_decomp {u x y} hu hx hy huxy := by
    rcases le_total u x with hux | hxu
    · exact ⟨u, 0, hu, hux, le_rfl, hy, (add_zero u).symm⟩
    · obtain ⟨w, rfl⟩ := exists_add_of_le hxu
      have hw : 0 ≤ w := by simpa only [zero_add] using self_le_add_right (0 : M) w
      exact ⟨x, w, hx, le_rfl, hw, le_of_add_le_add_left huxy, rfl⟩

end HasRieszDecomposition

namespace Prod

/-- Binary products inherit `HasRieszDecomposition` coordinatewise. -/
@[expose] instance instHasRieszDecomposition {M N : Type*} [AddCommMonoid M] [LE M]
    [HasRieszDecomposition M] [AddCommMonoid N] [LE N] [HasRieszDecomposition N] :
    HasRieszDecomposition (M × N) where
  exists_decomp {_ _ _} hu hx hy huxy := by
    obtain ⟨u₁M, u₂M, h1M, h2M, h3M, h4M, h5M⟩ :=
      HasRieszDecomposition.exists_decomp hu.1 hx.1 hy.1 huxy.1
    obtain ⟨u₁N, u₂N, h1N, h2N, h3N, h4N, h5N⟩ :=
      HasRieszDecomposition.exists_decomp hu.2 hx.2 hy.2 huxy.2
    exact ⟨(u₁M, u₁N), (u₂M, u₂N), ⟨h1M, h1N⟩, ⟨h2M, h2N⟩, ⟨h3M, h3N⟩, ⟨h4M, h4N⟩,
      _root_.Prod.ext h5M h5N⟩

end Prod

namespace Pi

/-- Indexed `Pi` products inherit `HasRieszDecomposition` coordinatewise. -/
@[expose] instance instHasRieszDecomposition {ι : Type*} {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, LE (M i)] [∀ i, HasRieszDecomposition (M i)] :
    HasRieszDecomposition (∀ i, M i) where
  exists_decomp {u x y} hu hx hy huxy := by
    have hcoord : ∀ i : ι, ∃ p : M i × M i, 0 ≤ p.1 ∧ p.1 ≤ x i ∧ 0 ≤ p.2 ∧ p.2 ≤ y i ∧
        u i = p.1 + p.2 := fun i ↦ by
      obtain ⟨u₁, u₂, h1, h2, h3, h4, h5⟩ :=
        HasRieszDecomposition.exists_decomp (hu i) (hx i) (hy i) (huxy i)
      exact ⟨(u₁, u₂), h1, h2, h3, h4, h5⟩
    choose p hp using hcoord
    exact ⟨fun i ↦ (p i).1, fun i ↦ (p i).2, fun i ↦ (hp i).1, fun i ↦ (hp i).2.1,
      fun i ↦ (hp i).2.2.1, fun i ↦ (hp i).2.2.2.1, funext fun i ↦ (hp i).2.2.2.2⟩

end Pi

namespace Finsupp

/-- Finitely supported direct sums `ι →₀ M` over a partially ordered additive commutative monoid
inherit `HasRieszDecomposition` with coordinatewise order. -/
@[expose] instance instHasRieszDecomposition {ι M : Type*} [AddCommMonoid M] [PartialOrder M]
    [HasRieszDecomposition M] : HasRieszDecomposition (ι →₀ M) where
  exists_decomp {u x y} hu hx hy huxy := by
    classical
    have hcoord : ∀ i : ι, ∃ p : M × M, 0 ≤ p.1 ∧ p.1 ≤ x i ∧ 0 ≤ p.2 ∧ p.2 ≤ y i ∧
        u i = p.1 + p.2 := fun i ↦ by
      obtain ⟨u₁, u₂, h1, h2, h3, h4, h5⟩ :=
        HasRieszDecomposition.exists_decomp (hu i) (hx i) (hy i) (huxy i)
      exact ⟨(u₁, u₂), h1, h2, h3, h4, h5⟩
    choose p hp using hcoord
    let s := x.support ∪ y.support
    let mkPart (f : ι → M) (hf0 : ∀ i, 0 ≤ f i) (hsupp : ∀ i, i ∉ s → f i ≤ 0) : ι →₀ M :=
      { support := s.filter fun i ↦ f i ≠ 0
        toFun := f
        mem_support_toFun := fun i ↦ ⟨fun hi ↦ (Finset.mem_filter.mp hi).2, fun hne ↦
          Finset.mem_filter.mpr ⟨by by_contra his; exact hne (le_antisymm (hsupp i his) (hf0 i)),
            hne⟩⟩ }
    have hs1 : ∀ i, i ∉ s → (p i).1 ≤ 0 := fun i his ↦
      (hp i).2.1.trans_eq
        (_root_.Finsupp.notMem_support_iff.mp fun h ↦ his (Finset.mem_union_left _ h))
    have hs2 : ∀ i, i ∉ s → (p i).2 ≤ 0 := fun i his ↦
      (hp i).2.2.2.1.trans_eq
        (_root_.Finsupp.notMem_support_iff.mp fun h ↦ his (Finset.mem_union_right _ h))
    exact ⟨mkPart (fun i ↦ (p i).1) (fun i ↦ (hp i).1) hs1,
      mkPart (fun i ↦ (p i).2) (fun i ↦ (hp i).2.2.1) hs2,
      fun i ↦ (hp i).1, fun i ↦ (hp i).2.1, fun i ↦ (hp i).2.2.1,
      fun i ↦ (hp i).2.2.2.1, _root_.Finsupp.ext fun i ↦ (hp i).2.2.2.2⟩

end Finsupp

namespace DFinsupp

/-- Dependent finitely supported direct sums `Π₀ i, M i` over partially ordered additive
commutative monoids inherit `HasRieszDecomposition` with coordinatewise order. -/
@[expose] instance instHasRieszDecomposition {ι : Type*} {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, PartialOrder (M i)] [∀ i, HasRieszDecomposition (M i)] :
    HasRieszDecomposition (Π₀ i, M i) where
  exists_decomp {u x y} hu hx hy huxy := by
    have hcoord : ∀ i : ι, ∃ p : M i × M i, 0 ≤ p.1 ∧ p.1 ≤ x i ∧ 0 ≤ p.2 ∧ p.2 ≤ y i ∧
        u i = p.1 + p.2 := fun i ↦ by
      obtain ⟨u₁, u₂, h1, h2, h3, h4, h5⟩ :=
        HasRieszDecomposition.exists_decomp (hu i) (hx i) (hy i) (huxy i)
      exact ⟨(u₁, u₂), h1, h2, h3, h4, h5⟩
    choose p hp using hcoord
    obtain ⟨sx, hsx⟩ := x.support'.out
    obtain ⟨sy, hsy⟩ := y.support'.out
    refine ⟨{ toFun := fun i ↦ (p i).1
              support' := Trunc.mk ⟨sx, fun i ↦ (hsx i).imp_right fun hxi ↦
                le_antisymm ((hp i).2.1.trans_eq hxi) (hp i).1⟩ },
            { toFun := fun i ↦ (p i).2
              support' := Trunc.mk ⟨sy, fun i ↦ (hsy i).imp_right fun hyi ↦
                le_antisymm ((hp i).2.2.2.1.trans_eq hyi) (hp i).2.2.1⟩ },
            fun i ↦ (hp i).1, fun i ↦ (hp i).2.1, fun i ↦ (hp i).2.2.1,
            fun i ↦ (hp i).2.2.2.1, _root_.DFinsupp.ext fun i ↦ (hp i).2.2.2.2⟩

end DFinsupp

/-- Transport `HasRieszDecomposition` forward along an additive order isomorphism. -/
theorem HasRieszDecomposition.of_addOrderIso {M N : Type*} [AddCommMonoid M] [LE M]
    [HasRieszDecomposition M] [AddCommMonoid N] [LE N] (e : M ≃+ N)
    (hle : ∀ x y : M, e x ≤ e y ↔ x ≤ y) : HasRieszDecomposition N where
  exists_decomp {u x y} hu hx hy huxy := by
    have hle' : ∀ a b : N, e.symm a ≤ e.symm b ↔ a ≤ b := fun a b ↦ by
      rw [← hle, e.apply_symm_apply, e.apply_symm_apply]
    obtain ⟨u₁, u₂, h1, h2, h3, h4, h5⟩ := HasRieszDecomposition.exists_decomp
      (by simpa only [map_zero] using (hle' 0 u).mpr hu)
      (by simpa only [map_zero] using (hle' 0 x).mpr hx)
      (by simpa only [map_zero] using (hle' 0 y).mpr hy)
      (by simpa only [map_add] using (hle' u (x + y)).mpr huxy)
    refine ⟨e u₁, e u₂, by simpa only [map_zero] using (hle 0 u₁).mpr h1,
      by simpa only [e.apply_symm_apply] using (hle u₁ (e.symm x)).mpr h2,
      by simpa only [map_zero] using (hle 0 u₂).mpr h3,
      by simpa only [e.apply_symm_apply] using (hle u₂ (e.symm y)).mpr h4, ?_⟩
    rw [← map_add, ← h5, e.apply_symm_apply]

/-- Invariance of `HasRieszDecomposition` across an additive order isomorphism. -/
theorem AddEquiv.hasRieszDecomposition_iff {M N : Type*} [AddCommMonoid M] [LE M]
    [AddCommMonoid N] [LE N] (e : M ≃+ N) (hle : ∀ x y : M, e x ≤ e y ↔ x ≤ y) :
    HasRieszDecomposition M ↔ HasRieszDecomposition N :=
  ⟨fun _ ↦ HasRieszDecomposition.of_addOrderIso e hle, fun _ ↦
    HasRieszDecomposition.of_addOrderIso e.symm fun a b ↦ by
      rw [← hle, e.apply_symm_apply, e.apply_symm_apply]⟩

/-- Finite-sum Riesz decomposition: in a partially ordered additive commutative monoid satisfying
`IsOrderedAddMonoid` and `HasRieszDecomposition`, every `0 ≤ u ≤ ∑ i ∈ s, x i` (`0 ≤ x i`) splits
as `u = ∑ i ∈ s, g i` with `0 ≤ g i ≤ x i` for all `i ∈ s`. -/
theorem HasRieszDecomposition.exists_finset_sum_decomp {ι M : Type*} [AddCommMonoid M]
    [PartialOrder M] [IsOrderedAddMonoid M] [HasRieszDecomposition M] (s : Finset ι)
    {x : ι → M} {u : M} (hx : ∀ i ∈ s, 0 ≤ x i) (hu : 0 ≤ u) (hus : u ≤ ∑ i ∈ s, x i) :
    ∃ g : ι → M, (∀ i ∈ s, 0 ≤ g i ∧ g i ≤ x i) ∧ u = ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on generalizing u with
  | empty =>
    rw [Finset.sum_empty] at hus
    exact ⟨fun _ ↦ 0, fun _ hi ↦ (Finset.notMem_empty _ hi).elim,
      (le_antisymm hus hu).trans Finset.sum_empty.symm⟩
  | @insert i₀ s hi₀ ih =>
    rw [Finset.sum_insert hi₀] at hus
    have hxs : 0 ≤ ∑ j ∈ s, x j := Finset.sum_nonneg fun j hj ↦ hx j (Finset.mem_insert_of_mem hj)
    obtain ⟨u₁, v, hu₁0, hu₁x, hv0, hvs, rfl⟩ :=
      HasRieszDecomposition.exists_decomp hu (hx i₀ (Finset.mem_insert_self i₀ s)) hxs hus
    obtain ⟨g, hg, rfl⟩ := ih (fun j hj ↦ hx j (Finset.mem_insert_of_mem hj)) hv0 hvs
    refine ⟨Function.update g i₀ u₁, fun i hi ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hi with rfl | his
      · simpa only [Function.update_self] using ⟨hu₁0, hu₁x⟩
      · have hne : i ≠ i₀ := by rintro rfl; exact hi₀ his
        simpa only [Function.update_of_ne hne] using hg i his
    · rw [Finset.sum_insert hi₀, Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ i₀ := by rintro rfl; exact hi₀ hj
      exact (Function.update_of_ne hne u₁ g).symm

private lemma exists_two_finset_interp {P : Type*} [Preorder P]
    [_root_.Order.HasRieszInterpolation P] {a₁ a₂ : P} {t : Finset P} (ht : t.Nonempty)
    (h₁ : ∀ b ∈ t, a₁ ≤ b) (h₂ : ∀ b ∈ t, a₂ ≤ b) :
    ∃ d : P, a₁ ≤ d ∧ a₂ ≤ d ∧ ∀ b ∈ t, d ≤ b := by
  classical
  induction ht using Finset.Nonempty.cons_induction with
  | singleton b₀ =>
    exact ⟨b₀, h₁ b₀ (Finset.mem_singleton_self b₀), h₂ b₀ (Finset.mem_singleton_self b₀),
      fun b hb ↦ (Finset.mem_singleton.mp hb).symm.le⟩
  | cons b₀ t hb₀ _ht' ih =>
    obtain ⟨d', ha₁d', ha₂d', hd't⟩ :=
      ih (fun b hb ↦ h₁ b (Finset.mem_cons_of_mem hb))
        (fun b hb ↦ h₂ b (Finset.mem_cons_of_mem hb))
    obtain ⟨d, ha₁d, ha₂d, hdb₀, hdd'⟩ :=
      _root_.Order.HasRieszInterpolation.exists_between (h₁ b₀ (Finset.mem_cons_self b₀ t)) ha₁d'
        (h₂ b₀ (Finset.mem_cons_self b₀ t)) ha₂d'
    refine ⟨d, ha₁d, ha₂d, fun b hb ↦ ?_⟩
    rcases Finset.mem_cons.mp hb with rfl | hbt
    · exact hdb₀
    · exact hdd'.trans (hd't b hbt)

/-- Finite-set Riesz interpolation: in a preordered type satisfying `Order.HasRieszInterpolation`,
any nonempty finite `s, t : Finset P` with `∀ a ∈ s, ∀ b ∈ t, a ≤ b` admit an interpolant
`c : P`. -/
theorem Order.HasRieszInterpolation.exists_finset_interp {P : Type*} [Preorder P]
    [_root_.Order.HasRieszInterpolation P] {s t : Finset P} (hs : s.Nonempty) (ht : t.Nonempty)
    (hab : ∀ a ∈ s, ∀ b ∈ t, a ≤ b) :
    ∃ c : P, (∀ a ∈ s, a ≤ c) ∧ ∀ b ∈ t, c ≤ b := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a₀ =>
    exact ⟨a₀, fun a ha ↦ (Finset.mem_singleton.mp ha).le,
      fun b hb ↦ hab a₀ (Finset.mem_singleton_self a₀) b hb⟩
  | cons a₀ s ha₀ _hs' ih =>
    obtain ⟨c', hc's, hc't⟩ := ih fun a ha b hb ↦ hab a (Finset.mem_cons_of_mem ha) b hb
    obtain ⟨c, ha₀c, hc'c, hct⟩ :=
      exists_two_finset_interp ht (fun b hb ↦ hab a₀ (Finset.mem_cons_self a₀ s) b hb) hc't
    refine ⟨c, fun a ha ↦ ?_, hct⟩
    rcases Finset.mem_cons.mp ha with rfl | has
    · exact ha₀c
    · exact (hc's a has).trans hc'c

/-! ### Section 3: Three-Way Equivalence on Ordered Abelian Groups & Pyramid Cone Counterexample -/

/-- On any partially ordered abelian group `G`, `HasRieszDecomposition G`,
`Order.HasRieszInterpolation G`, and nonnegative `2 × 2` sum refinement are equivalent. -/
theorem tfae_hasRieszDecomposition (G : Type*) [AddCommGroup G] [PartialOrder G]
    [IsOrderedAddMonoid G] :
    List.TFAE
      [ HasRieszDecomposition G,
        _root_.Order.HasRieszInterpolation G,
        ∀ ⦃x₁ x₂ y₁ y₂ : G⦄, 0 ≤ x₁ → 0 ≤ x₂ → 0 ≤ y₁ → 0 ≤ y₂ → x₁ + x₂ = y₁ + y₂ →
          ∃ z₁₁ z₁₂ z₂₁ z₂₂ : G, 0 ≤ z₁₁ ∧ 0 ≤ z₁₂ ∧ 0 ≤ z₂₁ ∧ 0 ≤ z₂₂ ∧
            z₁₁ + z₁₂ = x₁ ∧ z₂₁ + z₂₂ = x₂ ∧ z₁₁ + z₂₁ = y₁ ∧ z₁₂ + z₂₂ = y₂ ] := by
  tfae_have 1 → 2 := fun hR ↦ ⟨fun {a₁ a₂ b₁ b₂} h11 h12 h21 h22 ↦ by
    have huxy : b₁ - a₁ ≤ (b₁ - a₂) + (b₂ - a₁) := by
      rw [← sub_nonneg, show (b₁ - a₂) + (b₂ - a₁) - (b₁ - a₁) = b₂ - a₂ by abel]
      exact sub_nonneg.mpr h22
    obtain ⟨u₁, u₂, hu₁0, hu₁x, hu₂0, hu₂y, hu_eq⟩ :=
      @HasRieszDecomposition.exists_decomp G _ _ hR _ _ _
        (sub_nonneg.mpr h11) (sub_nonneg.mpr h21) (sub_nonneg.mpr h12) huxy
    have hc : b₁ - u₁ = a₁ + u₂ := by
      calc b₁ - u₁ = a₁ + (b₁ - a₁) - u₁ := by abel
        _ = a₁ + (u₁ + u₂) - u₁ := by rw [hu_eq]
        _ = a₁ + u₂ := by abel
    exact ⟨b₁ - u₁, hc ▸ le_add_of_nonneg_right hu₂0, le_sub_comm.mp hu₁x,
      sub_le_self b₁ hu₁0, hc ▸ le_sub_iff_add_le'.mp hu₂y⟩⟩
  tfae_have 2 → 3 := fun hI x₁ x₂ y₁ y₂ hx₁ hx₂ hy₁ hy₂ hsum ↦ by
    have ha₂b₂ : x₁ - y₂ ≤ y₁ := by
      have heq : x₁ - y₂ = y₁ - x₂ := by
        calc x₁ - y₂ = (x₁ + x₂) - y₂ - x₂ := by abel
          _ = (y₁ + y₂) - y₂ - x₂ := by rw [hsum]
          _ = y₁ - x₂ := by abel
      exact heq ▸ sub_le_self y₁ hx₂
    obtain ⟨z₁₁, hz₁₁0, ha₂z, hzx₁, hzy₁⟩ :=
      @_root_.Order.HasRieszInterpolation.exists_between G _ hI 0 (x₁ - y₂) x₁ y₁
        hx₁ hy₁ (sub_le_self x₁ hy₂) ha₂b₂
    refine ⟨z₁₁, x₁ - z₁₁, y₁ - z₁₁, y₂ - x₁ + z₁₁, hz₁₁0, sub_nonneg.mpr hzx₁,
      sub_nonneg.mpr hzy₁, ?_, by abel, ?_, by abel, by abel⟩
    · rw [show y₂ - x₁ + z₁₁ = z₁₁ - (x₁ - y₂) by abel]; exact sub_nonneg.mpr ha₂z
    · calc (y₁ - z₁₁) + (y₂ - x₁ + z₁₁) = (y₁ + y₂) - x₁ := by abel
        _ = (x₁ + x₂) - x₁ := by rw [← hsum]
        _ = x₂ := by abel
  tfae_have 3 → 1 := fun hRef ↦ ⟨fun {u x y} hu hx hy huxy ↦ by
    obtain ⟨z₁₁, z₁₂, z₂₁, z₂₂, hz₁₁, hz₁₂, hz₂₁, hz₂₂, h1, _, h3, h4⟩ :=
      hRef hu (sub_nonneg.mpr huxy) hx hy (by abel)
    exact ⟨z₁₁, z₁₂, hz₁₁, h3 ▸ le_add_of_nonneg_right hz₂₁,
      hz₁₂, h4 ▸ le_add_of_nonneg_right hz₂₂, h1.symm⟩⟩
  tfae_finish

/-- Equivalence between `HasRieszDecomposition` and `Order.HasRieszInterpolation` on an ordered
abelian group. -/
theorem hasRieszDecomposition_iff_hasRieszInterpolation (G : Type*) [AddCommGroup G]
    [PartialOrder G] [IsOrderedAddMonoid G] :
    HasRieszDecomposition G ↔ _root_.Order.HasRieszInterpolation G :=
  (tfae_hasRieszDecomposition G).out 1 2

/-- Equivalence between `HasRieszDecomposition` and nonnegative `2 × 2` sum refinement on an
ordered abelian group. -/
theorem hasRieszDecomposition_iff_two_by_two_refinement (G : Type*) [AddCommGroup G]
    [PartialOrder G] [IsOrderedAddMonoid G] :
    HasRieszDecomposition G ↔
      ∀ ⦃x₁ x₂ y₁ y₂ : G⦄, 0 ≤ x₁ → 0 ≤ x₂ → 0 ≤ y₁ → 0 ≤ y₂ → x₁ + x₂ = y₁ + y₂ →
        ∃ z₁₁ z₁₂ z₂₁ z₂₂ : G, 0 ≤ z₁₁ ∧ 0 ≤ z₁₂ ∧ 0 ≤ z₂₁ ∧ 0 ≤ z₂₂ ∧
          z₁₁ + z₁₂ = x₁ ∧ z₂₁ + z₂₂ = x₂ ∧ z₁₁ + z₂₁ = y₁ ∧ z₁₂ + z₂₂ = y₂ :=
  (tfae_hasRieszDecomposition G).out 1 3

/-- Three-dimensional real vector space `ℝ³` ordered by the salient four-ray pyramid cone
`C_pyr = {(x₀, x₁, x₂) ∈ ℝ³ | |x₀| + |x₁| ≤ x₂}`. -/
@[ext]
structure PyramidSpace where
  /-- Coordinate tuple `(x₀, x₁, x₂) : Fin 3 → ℝ`. -/
  coords : Fin 3 → ℝ

namespace PyramidSpace
/-- Explicit constructor building a point of `PyramidSpace` from its three real coordinates. -/
@[expose] def mk3 (x₀ x₁ x₂ : ℝ) : PyramidSpace where coords | 0 => x₀ | 1 => x₁ | 2 => x₂

/-- Definitional unfolding of `PyramidSpace.mk3`. -/
lemma mk3_def (x₀ x₁ x₂ : ℝ) : mk3 x₀ x₁ x₂ = ⟨fun | 0 => x₀ | 1 => x₁ | 2 => x₂⟩ := rfl

/-- The `0`-th coordinate of `PyramidSpace.mk3 x₀ x₁ x₂` is `x₀`. -/
@[simp, grind =] lemma mk3_coords_zero (x₀ x₁ x₂ : ℝ) : (mk3 x₀ x₁ x₂).coords 0 = x₀ := rfl

/-- The `1`-st coordinate of `PyramidSpace.mk3 x₀ x₁ x₂` is `x₁`. -/
@[simp, grind =] lemma mk3_coords_one (x₀ x₁ x₂ : ℝ) : (mk3 x₀ x₁ x₂).coords 1 = x₁ := rfl

/-- The `2`-nd coordinate of `PyramidSpace.mk3 x₀ x₁ x₂` is `x₂`. -/
@[simp, grind =] lemma mk3_coords_two (x₀ x₁ x₂ : ℝ) : (mk3 x₀ x₁ x₂).coords 2 = x₂ := rfl

/-- Zero vector in `PyramidSpace`. -/
instance instZero : Zero PyramidSpace := ⟨⟨0⟩⟩

/-- Coordinatewise addition in `PyramidSpace`. -/
instance instAdd : Add PyramidSpace := ⟨fun v w ↦ ⟨v.coords + w.coords⟩⟩

/-- Coordinatewise negation in `PyramidSpace`. -/
instance instNeg : Neg PyramidSpace := ⟨fun v ↦ ⟨-v.coords⟩⟩

/-- Coordinatewise subtraction in `PyramidSpace`. -/
instance instSub : Sub PyramidSpace := ⟨fun v w ↦ ⟨v.coords - w.coords⟩⟩

/-- Coordinatewise scalar action on `PyramidSpace`. -/
instance instSMul (R : Type*) [SMul R ℝ] : SMul R PyramidSpace :=
  ⟨fun r v ↦ ⟨r • v.coords⟩⟩

/-- Coordinates of `0 : PyramidSpace` are `0`. -/
@[simp, grind =] lemma zero_coords : (0 : PyramidSpace).coords = 0 := rfl

/-- Coordinates of a sum in `PyramidSpace` are the pointwise sum of coordinates. -/
@[simp, grind =] lemma add_coords (v w : PyramidSpace) : (v + w).coords = v.coords + w.coords := rfl

/-- Coordinates of a negation in `PyramidSpace` are the negated coordinates. -/
@[simp, grind =] lemma neg_coords (v : PyramidSpace) : (-v).coords = -v.coords := rfl

/-- Coordinates of a difference in `PyramidSpace` are the pointwise difference of coordinates. -/
@[simp, grind =] lemma sub_coords (v w : PyramidSpace) : (v - w).coords = v.coords - w.coords := rfl

/-- Coordinates of a scalar multiple in `PyramidSpace` are the scaled coordinates. -/
@[simp, grind =] lemma smul_coords {R : Type*} [SMul R ℝ] (r : R) (v : PyramidSpace) :
    (r • v).coords = r • v.coords := rfl

/-- Coordinatewise additive commutative group structure on `PyramidSpace`. -/
instance instAddCommGroup : AddCommGroup PyramidSpace where
  add_assoc a b c := PyramidSpace.ext (add_assoc a.coords b.coords c.coords)
  zero_add a := PyramidSpace.ext (zero_add a.coords)
  add_zero a := PyramidSpace.ext (add_zero a.coords)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := PyramidSpace.ext (neg_add_cancel a.coords)
  add_comm a b := PyramidSpace.ext (add_comm a.coords b.coords)
  sub_eq_add_neg a b := PyramidSpace.ext (sub_eq_add_neg a.coords b.coords)

/-- Real vector-space structure on `PyramidSpace`. -/
instance instModule : Module ℝ PyramidSpace where
  one_smul v := PyramidSpace.ext (funext fun i ↦ one_smul ℝ (v.coords i))
  mul_smul r s v := PyramidSpace.ext (funext fun i ↦ mul_smul r s (v.coords i))
  smul_zero r := PyramidSpace.ext (funext fun _ ↦ smul_zero r)
  smul_add r v w := PyramidSpace.ext (funext fun i ↦ smul_add r (v.coords i) (w.coords i))
  add_smul r s v := PyramidSpace.ext (funext fun i ↦ add_smul r s (v.coords i))
  zero_smul v := PyramidSpace.ext (funext fun i ↦ zero_smul ℝ (v.coords i))

/-- `PyramidSpace` is a nontrivial real vector space (`0 ≠ (1, 1, 1)`). -/
instance instNontrivial : Nontrivial PyramidSpace :=
  ⟨0, mk3 1 1 1, fun h ↦ zero_ne_one (congr_fun (congr_arg coords h) 0)⟩

/-- Order on `PyramidSpace` induced by the four-ray pyramid cone `|x₀| + |x₁| ≤ x₂`. -/
instance instLE : LE PyramidSpace where
  le v w := |w.coords 0 - v.coords 0| + |w.coords 1 - v.coords 1| ≤ w.coords 2 - v.coords 2

/-- Coordinate characterization of `≤` in `PyramidSpace`. -/
@[simp, grind =] lemma le_iff {v w : PyramidSpace} :
    v ≤ w ↔ |w.coords 0 - v.coords 0| + |w.coords 1 - v.coords 1| ≤ w.coords 2 - v.coords 2 :=
  Iff.rfl

/-- Coordinate characterization of nonnegativity `0 ≤ v` in `PyramidSpace`. -/
@[grind =] lemma nonneg_iff {v : PyramidSpace} :
    0 ≤ v ↔ |v.coords 0| + |v.coords 1| ≤ v.coords 2 := by simp [le_iff]

/-- Partial order on `PyramidSpace` defined by the salient pyramid cone. -/
instance instPartialOrder : PartialOrder PyramidSpace where
  le_refl _ := by simp [le_iff]
  le_trans a b c hab hbc := by
    rw [le_iff] at hab hbc ⊢
    have h0 := abs_add_le (b.coords 0 - a.coords 0) (c.coords 0 - b.coords 0)
    have h1 := abs_add_le (b.coords 1 - a.coords 1) (c.coords 1 - b.coords 1)
    rw [sub_add_sub_cancel'] at h0 h1; linarith
  le_antisymm a b hab hba := by
    rw [le_iff] at hab hba
    have h0_nonneg : 0 ≤ |b.coords 0 - a.coords 0| := abs_nonneg _
    have h1_nonneg : 0 ≤ |b.coords 1 - a.coords 1| := abs_nonneg _
    have h0_eq : |a.coords 0 - b.coords 0| = |b.coords 0 - a.coords 0| := abs_sub_comm _ _
    have h1_eq : |a.coords 1 - b.coords 1| = |b.coords 1 - a.coords 1| := abs_sub_comm _ _
    have hc0 : a.coords 0 = b.coords 0 := (sub_eq_zero.mp (abs_eq_zero.mp (by linarith))).symm
    have hc1 : a.coords 1 = b.coords 1 := (sub_eq_zero.mp (abs_eq_zero.mp (by linarith))).symm
    have hc2 : a.coords 2 = b.coords 2 := by linarith
    exact PyramidSpace.ext (funext fun | ⟨0, _⟩ => hc0 | ⟨1, _⟩ => hc1 | ⟨2, _⟩ => hc2)

/-- Translation-invariant ordered additive monoid structure on `PyramidSpace`. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid PyramidSpace where
  add_le_add_left a b hab c := by rw [le_iff] at hab ⊢; simpa [add_sub_add_left_eq_sub] using hab

/-- Ordered `ℝ`-module structure on `PyramidSpace`. -/
instance instIsOrderedModule : IsOrderedModule ℝ PyramidSpace where
  smul_le_smul_of_nonneg_left {r} hr {a b} hab := by
    rw [le_iff] at hab ⊢
    simp only [smul_coords, _root_.Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul,
      abs_of_nonneg hr, ← mul_add]
    exact mul_le_mul_of_nonneg_left hab hr
  smul_le_smul_of_nonneg_right {v} hv {r s} hrs := by
    rw [nonneg_iff] at hv; rw [le_iff]
    simp only [smul_coords, _root_.Pi.smul_apply, smul_eq_mul, ← sub_mul, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr hrs)]
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hrs)

end PyramidSpace
/-- `PyramidSpace` fails the Riesz decomposition property: `u = (0, 1, 1)` satisfies
`0 ≤ u ≤ (1, 0, 1) + (-1, 0, 1)`, yet `[0, (1, 0, 1)]` and `[0, (-1, 0, 1)]` both have vanishing
second coordinate. -/
theorem not_hasRieszDecomposition_pyramidSpace : ¬ HasRieszDecomposition PyramidSpace := by
  intro hR
  let x := PyramidSpace.mk3 1 0 1; let y := PyramidSpace.mk3 (-1) 0 1
  let u := PyramidSpace.mk3 0 1 1
  have huxy : u ≤ x + y := by
    simp only [u, x, y, PyramidSpace.le_iff, PyramidSpace.add_coords, _root_.Pi.add_apply,
      PyramidSpace.mk3_coords_zero, PyramidSpace.mk3_coords_one, PyramidSpace.mk3_coords_two]
    norm_num
  obtain ⟨u₁, u₂, hu₁0, hu₁x, hu₂0, hu₂y, hu_eq⟩ :=
    HasRieszDecomposition.exists_decomp (by simp [u]) (by simp [x]) (by simp [y]) huxy
  rw [PyramidSpace.nonneg_iff] at hu₁0 hu₂0; rw [PyramidSpace.le_iff] at hu₁x hu₂y
  simp only [x, y, PyramidSpace.mk3_coords_zero, PyramidSpace.mk3_coords_one,
    PyramidSpace.mk3_coords_two, zero_sub, abs_neg] at hu₁x hu₂y
  have htri1 : 1 ≤ |u₁.coords 0| + |1 - u₁.coords 0| := by
    simpa [add_sub_cancel] using abs_add_le (u₁.coords 0) (1 - u₁.coords 0)
  have htri2 : 1 ≤ |u₂.coords 0| + |-1 - u₂.coords 0| := by
    simpa [add_sub_cancel] using abs_add_le (u₂.coords 0) (-1 - u₂.coords 0)
  have h01 : 0 ≤ |u₁.coords 1| := abs_nonneg _; have h02 : 0 ≤ |u₂.coords 1| := abs_nonneg _
  have hc1_u₁ : u₁.coords 1 = 0 := abs_eq_zero.mp (by linarith)
  have hc1_u₂ : u₂.coords 1 = 0 := abs_eq_zero.mp (by linarith)
  have hc1_eq := congr_fun (congr_arg PyramidSpace.coords hu_eq) 1
  simp [u, hc1_u₁, hc1_u₂] at hc1_eq

/-- `PyramidSpace` fails the Riesz interpolation property. -/
theorem not_hasRieszInterpolation_pyramidSpace :
    ¬ _root_.Order.HasRieszInterpolation PyramidSpace :=
  fun hI ↦ not_hasRieszDecomposition_pyramidSpace
    ((hasRieszDecomposition_iff_hasRieszInterpolation PyramidSpace).mpr hI)

/-- Nontrivial positive witness for `HasRieszDecomposition` (`ℤ`, and also `ℝ × ℝ`). -/
theorem exists_nontrivial_hasRieszDecomposition :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Lattice G),
      IsOrderedAddMonoid G ∧ Nontrivial G ∧ HasRieszDecomposition G ∧
        HasRieszDecomposition (ℝ × ℝ) :=
  ⟨ℤ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- Nontrivial positive witness for `Order.HasRieszInterpolation` (`ℤ`, and also `ℝ × ℝ`). -/
theorem exists_nontrivial_hasRieszInterpolation :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Lattice G),
      IsOrderedAddMonoid G ∧ Nontrivial G ∧ _root_.Order.HasRieszInterpolation G ∧
        _root_.Order.HasRieszInterpolation (ℝ × ℝ) :=
  ⟨ℤ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- Nontrivial negative witness: an ordered `ℝ`-vector space failing `HasRieszDecomposition`. -/
theorem exists_nontrivial_not_hasRieszDecomposition :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : PartialOrder V) (_ : Module ℝ V),
      IsOrderedAddMonoid V ∧ IsOrderedModule ℝ V ∧ Nontrivial V ∧ ¬ HasRieszDecomposition V :=
  ⟨PyramidSpace, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, not_hasRieszDecomposition_pyramidSpace⟩

/-- Nontrivial negative witness: an ordered `ℝ`-vector space failing
`Order.HasRieszInterpolation`. -/
theorem exists_nontrivial_not_hasRieszInterpolation :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : PartialOrder V) (_ : Module ℝ V),
      IsOrderedAddMonoid V ∧ IsOrderedModule ℝ V ∧ Nontrivial V ∧
        ¬ _root_.Order.HasRieszInterpolation V :=
  ⟨PyramidSpace, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, not_hasRieszInterpolation_pyramidSpace⟩

/-! ### Section 4: Riesz Homomorphisms and Solid Kernels -/

namespace LinearMap
variable {R E F G : Type*} [Semiring R]
  [AddCommMonoid E] [Lattice E] [Module R E]
  [AddCommMonoid F] [Lattice F] [Module R F]
  [AddCommMonoid G] [Lattice G] [Module R G]

/-- An `R`-linear map `T : E →ₗ[R] F` between lattice-ordered `R`-modules is a *Riesz homomorphism*
if it preserves binary lattice joins: `T (x ⊔ y) = T x ⊔ T y` for all `x, y : E`. -/
@[expose] def IsRieszHom (T : E →ₗ[R] F) : Prop := ∀ x y : E, T (x ⊔ y) = T x ⊔ T y

/-- Characterization unfolding `PaperLib.LinearMap.IsRieszHom` as binary-join preservation. -/
@[grind =]
lemma isRieszHom_iff {T : E →ₗ[R] F} :
    IsRieszHom T ↔ ∀ x y : E, T (x ⊔ y) = T x ⊔ T y := Iff.rfl

/-- Applying `PaperLib.LinearMap.IsRieszHom` to a binary join `x ⊔ y`. -/
theorem IsRieszHom.map_sup {T : E →ₗ[R] F} (hT : IsRieszHom T) (x y : E) :
    T (x ⊔ y) = T x ⊔ T y := hT x y

/-- Every Riesz homomorphism is monotone (`x ≤ y → T x ≤ T y`). -/
theorem IsRieszHom.monotone {T : E →ₗ[R] F} (hT : IsRieszHom T) : Monotone T :=
  fun x y hxy ↦ by rw [← sup_eq_right, ← hT x y, sup_eq_right.mpr hxy]

/-- Reinterpret an unbundled linear map satisfying `IsRieszHom` as a `PositiveLinearMap`. -/
@[expose] def IsRieszHom.toPositiveLinearMap {T : E →ₗ[R] F} (hT : IsRieszHom T) : E →ₚ[R] F where
  toLinearMap := T
  monotone' := hT.monotone

/-- Evaluating `hT.toPositiveLinearMap` at `x` agrees with `T x`. -/
@[simp, grind =] lemma IsRieszHom.toPositiveLinearMap_apply {T : E →ₗ[R] F} (hT : IsRieszHom T)
    (x : E) : hT.toPositiveLinearMap x = T x := rfl

/-- The underlying linear map of `hT.toPositiveLinearMap` is `T`. -/
@[simp, grind =] lemma IsRieszHom.toPositiveLinearMap_toLinearMap {T : E →ₗ[R] F}
    (hT : IsRieszHom T) : hT.toPositiveLinearMap.toLinearMap = T := rfl

/-- Every Riesz homomorphism maps nonnegative elements to nonnegative elements. -/
theorem IsRieszHom.nonneg_of_nonneg {T : E →ₗ[R] F} (hT : IsRieszHom T) {x : E} (hx : 0 ≤ x) :
    0 ≤ T x := by simpa only [map_zero] using hT.monotone hx

/-- The identity linear map is a Riesz homomorphism. -/
theorem isRieszHom_id : IsRieszHom (_root_.LinearMap.id : E →ₗ[R] E) := fun _ _ ↦ rfl

/-- The zero linear map is a Riesz homomorphism. -/
theorem isRieszHom_zero : IsRieszHom (0 : E →ₗ[R] F) := fun _ _ ↦ (sup_idem 0).symm

/-- Composition of Riesz homomorphisms is a Riesz homomorphism. -/
theorem IsRieszHom.comp {S : F →ₗ[R] G} {T : E →ₗ[R] F} (hS : IsRieszHom S) (hT : IsRieszHom T) :
    IsRieszHom (S.comp T) :=
  fun x y ↦ by simp only [_root_.LinearMap.comp_apply, hT x y, hS (T x) (T y)]

/-- First-coordinate projection `LinearMap.fst R E F` is a Riesz homomorphism. -/
theorem isRieszHom_fst : IsRieszHom (_root_.LinearMap.fst R E F) := fun _ _ ↦ rfl

/-- Second-coordinate projection `LinearMap.snd R E F` is a Riesz homomorphism. -/
theorem isRieszHom_snd : IsRieszHom (_root_.LinearMap.snd R E F) := fun _ _ ↦ rfl

end LinearMap

/-- Bundled `R`-linear Riesz homomorphisms `Hom_{Riesz, R}(E, F)` between lattice-ordered
`R`-modules `E` and `F`, combining `E →ₗ[R] F` and `SupHom E F`. -/
structure RieszHom (R E F : Type*) [Semiring R] [AddCommMonoid E] [Lattice E] [Module R E]
    [AddCommMonoid F] [Lattice F] [Module R F] extends E →ₗ[R] F, SupHom E F

/-- The `LinearMap` underlying a bundled `RieszHom`. -/
add_decl_doc RieszHom.toLinearMap

/-- The `SupHom` underlying a bundled `RieszHom`. -/
add_decl_doc RieszHom.toSupHom

namespace RieszHom
variable {R E F G H : Type*} [Semiring R]
  [AddCommMonoid E] [Lattice E] [Module R E]
  [AddCommMonoid F] [Lattice F] [Module R F]
  [AddCommMonoid G] [Lattice G] [Module R G]
  [AddCommMonoid H] [Lattice H] [Module R H]

/-- Function-like coercion for bundled Riesz homomorphisms. -/
instance instFunLike : FunLike (RieszHom R E F) E F where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

/-- `RieszHom R E F` is a `LinearMapClass`. -/
instance instLinearMapClass : LinearMapClass (RieszHom R E F) R E F where
  map_add f := f.toLinearMap.map_add'
  map_smulₛₗ f := f.toLinearMap.map_smul'

/-- `RieszHom R E F` is a `SupHomClass`. -/
instance instSupHomClass : SupHomClass (RieszHom R E F) E F where map_sup f := f.map_sup'

/-- Extensionality for bundled `RieszHom`s by pointwise evaluation. -/
@[ext] theorem ext {f g : RieszHom R E F} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- The underlying `toFun` field of a `RieszHom` equals its function coercion. -/
@[simp, grind =] lemma toFun_eq_coe (f : RieszHom R E F) : f.toFun = f := rfl

/-- Coercion of `f.toLinearMap` to a function agrees with `f`. -/
@[simp, grind =] lemma coe_toLinearMap (f : RieszHom R E F) : ⇑f.toLinearMap = f := rfl

/-- Coercion of `f.toSupHom` to a function agrees with `f`. -/
@[simp, grind =] lemma coe_toSupHom (f : RieszHom R E F) : ⇑f.toSupHom = f := rfl

/-- Function coercion of `RieszHom.mk f hf` agrees with `f`. -/
@[simp, grind =] lemma coe_mk (f : E →ₗ[R] F) (hf) : ⇑(mk f hf) = f := rfl

/-- Injectivity of `RieszHom.toLinearMap`. -/
@[simp, grind =] lemma toLinearMap_inj {f g : RieszHom R E F} :
    f.toLinearMap = g.toLinearMap ↔ f = g :=
  ⟨fun h ↦ ext fun x ↦ congr_arg (· x) h, congr_arg toLinearMap⟩

/-- Construct a bundled `RieszHom` from a linear map and a proof of `LinearMap.IsRieszHom`. -/
@[expose] def ofIsRieszHom (T : E →ₗ[R] F) (hT : LinearMap.IsRieszHom T) : RieszHom R E F where
  toLinearMap := T
  map_sup' := hT

/-- Definitional unfolding of `RieszHom.ofIsRieszHom`. -/
lemma ofIsRieszHom_def (T : E →ₗ[R] F) (hT : LinearMap.IsRieszHom T) :
    ofIsRieszHom T hT = ⟨T, hT⟩ := rfl

/-- Evaluation of `RieszHom.ofIsRieszHom T hT` at `x` equals `T x`. -/
@[simp, grind =] lemma ofIsRieszHom_apply (T : E →ₗ[R] F) (hT : LinearMap.IsRieszHom T) (x : E) :
    ofIsRieszHom T hT x = T x := rfl

/-- The underlying linear map of `RieszHom.ofIsRieszHom T hT` is `T`. -/
@[simp, grind =] lemma ofIsRieszHom_toLinearMap (T : E →ₗ[R] F) (hT : LinearMap.IsRieszHom T) :
    (ofIsRieszHom T hT).toLinearMap = T := rfl

/-- Every bundled `RieszHom` satisfies `LinearMap.IsRieszHom` on its underlying `LinearMap`. -/
theorem isRieszHom_toLinearMap (f : RieszHom R E F) : LinearMap.IsRieszHom f.toLinearMap :=
  f.map_sup'

variable (R E) in
/-- Identity bundled Riesz homomorphism on `E`. -/
@[expose] protected def id : RieszHom R E E where
  toLinearMap := _root_.LinearMap.id
  map_sup' _ _ := rfl

/-- `RieszHom R E E` is inhabited by `RieszHom.id R E`. -/
instance instInhabited : Inhabited (RieszHom R E E) := ⟨RieszHom.id R E⟩

/-- Function coercion of `RieszHom.id R E` is the identity function. -/
@[simp, grind =] lemma coe_id : ⇑(RieszHom.id R E) = _root_.id := rfl

/-- Evaluating `RieszHom.id R E` at `x` returns `x`. -/
@[simp, grind =] lemma id_apply (x : E) : RieszHom.id R E x = x := rfl

/-- The underlying linear map of `RieszHom.id R E` is `LinearMap.id`. -/
@[simp, grind =] lemma toLinearMap_id : (RieszHom.id R E).toLinearMap = _root_.LinearMap.id := rfl

/-- Composition of bundled Riesz homomorphisms. -/
@[expose] def comp (g : RieszHom R F G) (f : RieszHom R E F) : RieszHom R E G where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_sup' := g.isRieszHom_toLinearMap.comp f.isRieszHom_toLinearMap

/-- Function coercion of `g.comp f` is function composition `g ∘ f`. -/
@[simp, grind =] lemma coe_comp (g : RieszHom R F G) (f : RieszHom R E F) : ⇑(g.comp f) = g ∘ f :=
  rfl

/-- Evaluating `g.comp f` at `x` gives `g (f x)`. -/
@[simp, grind =] lemma comp_apply (g : RieszHom R F G) (f : RieszHom R E F) (x : E) :
    (g.comp f) x = g (f x) := rfl

/-- The underlying linear map of `g.comp f` is the composition of underlying linear maps. -/
@[simp, grind =] lemma toLinearMap_comp (g : RieszHom R F G) (f : RieszHom R E F) :
    (g.comp f).toLinearMap = g.toLinearMap.comp f.toLinearMap := rfl

/-- Associativity of composition for bundled `RieszHom`s. -/
@[simp, grind =] lemma comp_assoc (h : RieszHom R G H) (g : RieszHom R F G) (f : RieszHom R E F) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- Right identity law for `RieszHom.comp`. -/
@[simp, grind =] lemma comp_id (f : RieszHom R E F) : f.comp (RieszHom.id R E) = f := rfl

/-- Left identity law for `RieszHom.comp`. -/
@[simp, grind =] lemma id_comp (f : RieszHom R E F) : (RieszHom.id R F).comp f = f := rfl

/-- Canonical forgetful map from bundled Riesz homomorphisms to `PositiveLinearMap`. -/
@[expose] def toPositiveLinearMap (f : RieszHom R E F) : E →ₚ[R] F := PositiveLinearMap.ofClass f

/-- Definitional unfolding of `RieszHom.toPositiveLinearMap`. -/
lemma toPositiveLinearMap_def (f : RieszHom R E F) :
    f.toPositiveLinearMap = PositiveLinearMap.ofClass f := rfl

/-- Evaluating `f.toPositiveLinearMap` at `x` gives `f x`. -/
@[simp, grind =] lemma toPositiveLinearMap_apply (f : RieszHom R E F) (x : E) :
    f.toPositiveLinearMap x = f x := rfl

/-- The underlying linear map of `f.toPositiveLinearMap` is `f.toLinearMap`. -/
@[simp, grind =] lemma toPositiveLinearMap_toLinearMap (f : RieszHom R E F) :
    f.toPositiveLinearMap.toLinearMap = f.toLinearMap := rfl

/-- `RieszHom.toPositiveLinearMap` maps `RieszHom.id R E` to `PositiveLinearMap.id R E`. -/
@[simp, grind =] lemma toPositiveLinearMap_id :
    (RieszHom.id R E).toPositiveLinearMap = PositiveLinearMap.id R E := rfl

/-- `RieszHom.toPositiveLinearMap` preserves composition. -/
@[simp, grind =] lemma toPositiveLinearMap_comp (g : RieszHom R F G) (f : RieszHom R E F) :
    (g.comp f).toPositiveLinearMap = g.toPositiveLinearMap.comp f.toPositiveLinearMap := rfl

end RieszHom

namespace LinearMap
variable {R E F : Type*} [Semiring R]
  [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module R E]
  [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module R F]

/-- Five-way equivalence characterizing Riesz homomorphisms `T : E →ₗ[R] F` between modules whose
underlying additive structures are lattice-ordered abelian groups: preservation of `⊔`, `⊓`, `x⁺`,
`|x|`, and disjointness `T x⁺ ⊓ T x⁻ = 0`. -/
theorem tfae_isRieszHom (T : E →ₗ[R] F) :
    List.TFAE
      [ IsRieszHom T,
        ∀ x y : E, T (x ⊓ y) = T x ⊓ T y,
        ∀ x : E, T x⁺ = (T x)⁺,
        ∀ x : E, T |x| = |T x|,
        ∀ x : E, T x⁺ ⊓ T x⁻ = 0 ] := by
  tfae_have 1 → 2 := fun h x y ↦ by
    calc T (x ⊓ y) = T (-(-x ⊔ -y)) := by rw [neg_sup, neg_neg, neg_neg]
      _ = -(T (-x) ⊔ T (-y)) := by rw [map_neg, h]
      _ = -(-T x ⊔ -T y) := by rw [map_neg, map_neg]
      _ = T x ⊓ T y := by rw [neg_sup, neg_neg, neg_neg]
  tfae_have 2 → 3 := fun h x ↦ by
    calc T x⁺ = T (-(-x ⊓ 0)) := by rw [posPart_def, neg_inf, neg_neg, neg_zero]
      _ = -(-T x ⊓ 0) := by rw [map_neg, h, map_neg, map_zero]
      _ = (T x)⁺ := by rw [posPart_def, neg_inf, neg_neg, neg_zero]
  tfae_have 3 → 1 := fun h x y ↦ by
    rw [sup_eq_add_posPart_sub, map_add, h, map_sub, ← sup_eq_add_posPart_sub]
  tfae_have 3 → 4 := fun h x ↦ by
    calc T |x| = T (x⁺ + (-x)⁺) := by rw [posPart_neg, posPart_add_negPart]
      _ = (T x)⁺ + (-T x)⁺ := by rw [map_add, h, h, map_neg]
      _ = |T x| := by rw [posPart_neg, posPart_add_negPart]
  tfae_have 4 → 5 := fun h x ↦ by
    set a := T x⁺; set b := T x⁻
    have hab_sub : a - b = T x := by simp only [a, b, ← map_sub, posPart_sub_negPart]
    have hab_add : a + b = |T x| := by rw [← h x, ← posPart_add_negPart x, map_add]
    have ha_sub : a - (a ⊓ b) = (T x)⁺ := by
      rw [sub_inf, sub_self, hab_sub, sup_comm, posPart_def]
    have hb_sub : b - (a ⊓ b) = (T x)⁻ := by
      rw [sub_inf, sub_self, ← neg_sub, hab_sub, negPart_def]
    have hsum : a + b - 2 • (a ⊓ b) = a + b := by
      calc a + b - 2 • (a ⊓ b) = (a - (a ⊓ b)) + (b - (a ⊓ b)) := by rw [two_nsmul]; abel
        _ = |T x| := by rw [ha_sub, hb_sub, posPart_add_negPart]
        _ = a + b := hab_add.symm
    have htwo : 2 • (a ⊓ b) = 0 := by rw [← sub_sub_cancel (a + b) (2 • (a ⊓ b)), hsum, sub_self]
    exact le_antisymm
      (neg_nonneg.mp (nsmul_two_semiclosed (by rw [smul_neg, htwo, neg_zero])))
      (nsmul_two_semiclosed htwo.symm.le)
  tfae_have 5 → 3 := fun h x ↦ by
    set a := T x⁺; set b := T x⁻
    have hab_sub : a - b = T x := by simp only [a, b, ← map_sub, posPart_sub_negPart]
    calc a = a - (a ⊓ b) := by rw [h x, sub_zero]
      _ = (a - a) ⊔ (a - b) := sub_inf a b a
      _ = (T x)⁺ := by rw [sub_self, hab_sub, sup_comm, posPart_def]
  tfae_finish

/-- Characterization of `PaperLib.LinearMap.IsRieszHom` via preservation of binary meets. -/
theorem isRieszHom_iff_map_inf {T : E →ₗ[R] F} :
    IsRieszHom T ↔ ∀ x y : E, T (x ⊓ y) = T x ⊓ T y := (tfae_isRieszHom T).out 1 2

/-- Characterization of `PaperLib.LinearMap.IsRieszHom` via preservation of positive parts. -/
theorem isRieszHom_iff_map_posPart {T : E →ₗ[R] F} :
    IsRieszHom T ↔ ∀ x : E, T x⁺ = (T x)⁺ := (tfae_isRieszHom T).out 1 3

/-- Characterization of `PaperLib.LinearMap.IsRieszHom` via preservation of moduli `|x|`. -/
theorem isRieszHom_iff_map_abs {T : E →ₗ[R] F} :
    IsRieszHom T ↔ ∀ x : E, T |x| = |T x| := (tfae_isRieszHom T).out 1 4

/-- Characterization of `PaperLib.LinearMap.IsRieszHom` via disjointness `T x⁺ ⊓ T x⁻ = 0`. -/
theorem isRieszHom_iff_inf_posPart_negPart_eq_zero {T : E →ₗ[R] F} :
    IsRieszHom T ↔ ∀ x : E, T x⁺ ⊓ T x⁻ = 0 := (tfae_isRieszHom T).out 1 5

/-- A Riesz homomorphism preserves binary meets. -/
theorem IsRieszHom.map_inf {T : E →ₗ[R] F} (hT : IsRieszHom T) (x y : E) :
    T (x ⊓ y) = T x ⊓ T y := isRieszHom_iff_map_inf.mp hT x y

/-- A Riesz homomorphism preserves positive parts. -/
theorem IsRieszHom.map_posPart {T : E →ₗ[R] F} (hT : IsRieszHom T) (x : E) :
    T x⁺ = (T x)⁺ := isRieszHom_iff_map_posPart.mp hT x

/-- A Riesz homomorphism preserves negative parts. -/
theorem IsRieszHom.map_negPart {T : E →ₗ[R] F} (hT : IsRieszHom T) (x : E) :
    T x⁻ = (T x)⁻ := by rw [← posPart_neg, hT.map_posPart, map_neg, posPart_neg]

/-- A Riesz homomorphism preserves lattice moduli `|x|`. -/
theorem IsRieszHom.map_abs {T : E →ₗ[R] F} (hT : IsRieszHom T) (x : E) :
    T |x| = |T x| := isRieszHom_iff_map_abs.mp hT x

/-- A Riesz homomorphism preserves disjointness `x ⊓ y = 0`. -/
theorem IsRieszHom.map_inf_eq_zero_of_inf_eq_zero {T : E →ₗ[R] F} (hT : IsRieszHom T) {x y : E}
    (hxy : x ⊓ y = 0) : T x ⊓ T y = 0 := by rw [← hT.map_inf, hxy, map_zero]

/-- The kernel of any Riesz homomorphism is a solid subset (`LatticeOrderedAddCommGroup.IsSolid`)
of the domain. -/
theorem IsRieszHom.isSolid_ker {T : E →ₗ[R] F} (hT : IsRieszHom T) :
    LatticeOrderedAddCommGroup.IsSolid (_root_.LinearMap.ker T : Set E) := by
  intro y hy x hxy
  rw [SetLike.mem_coe, _root_.LinearMap.mem_ker] at hy ⊢
  have hle : |T x| ≤ 0 := by
    calc |T x| = T |x| := (hT.map_abs x).symm
      _ ≤ T |y| := hT.monotone hxy
      _ = |T y| := hT.map_abs y
      _ = 0 := by simp [hy]
  exact le_antisymm (abs_le'.mp hle).1 (neg_nonpos.mp (abs_le'.mp hle).2)

end LinearMap

namespace RieszHom
variable {R E F : Type*} [Semiring R]
  [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module R E]
  [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module R F]

/-- Bundled `RieszHom`s between lattice-ordered abelian group modules satisfy `InfHomClass`. -/
instance instInfHomClass : InfHomClass (RieszHom R E F) E F where
  map_inf f := f.isRieszHom_toLinearMap.map_inf

/-- Bundled `RieszHom`s between lattice-ordered abelian group modules satisfy `LatticeHomClass`. -/
instance instLatticeHomClass : LatticeHomClass (RieszHom R E F) E F where

/-- A bundled `RieszHom` preserves positive parts. -/
@[grind =] theorem map_posPart (f : RieszHom R E F) (x : E) : f x⁺ = (f x)⁺ :=
  f.isRieszHom_toLinearMap.map_posPart x

/-- A bundled `RieszHom` preserves negative parts. -/
@[grind =] theorem map_negPart (f : RieszHom R E F) (x : E) : f x⁻ = (f x)⁻ :=
  f.isRieszHom_toLinearMap.map_negPart x

/-- A bundled `RieszHom` preserves lattice moduli `|x|`. -/
@[simp, grind =] theorem map_abs (f : RieszHom R E F) (x : E) : f |x| = |f x| :=
  f.isRieszHom_toLinearMap.map_abs x

/-- The kernel of a bundled `RieszHom` is solid. -/
theorem isSolid_ker (f : RieszHom R E F) :
    LatticeOrderedAddCommGroup.IsSolid (_root_.LinearMap.ker f.toLinearMap : Set E) :=
  f.isRieszHom_toLinearMap.isSolid_ker

end RieszHom

/-! ### Section 5: Nontrivial Separation Witnesses for Riesz Homomorphisms -/

/-- Positive `ℝ`-linear addition map `(x, y) ↦ x + y` from `ℝ × ℝ` to `ℝ`. -/
@[expose] def prodAddPositiveLinearMap : (ℝ × ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀ (_root_.LinearMap.fst ℝ ℝ ℝ + _root_.LinearMap.snd ℝ ℝ ℝ) fun _ hx ↦
    add_nonneg (_root_.Prod.le_def.mp hx).1 (_root_.Prod.le_def.mp hx).2

/-- Definitional unfolding of `prodAddPositiveLinearMap`. -/
lemma prodAddPositiveLinearMap_def : prodAddPositiveLinearMap =
    PositiveLinearMap.mk₀ (_root_.LinearMap.fst ℝ ℝ ℝ + _root_.LinearMap.snd ℝ ℝ ℝ) fun _ hx ↦
      add_nonneg (_root_.Prod.le_def.mp hx).1 (_root_.Prod.le_def.mp hx).2 := rfl

/-- Evaluating `prodAddPositiveLinearMap` at `(x₁, x₂)` returns `x₁ + x₂`. -/
@[simp, grind =]
lemma prodAddPositiveLinearMap_apply (x : ℝ × ℝ) : prodAddPositiveLinearMap x = x.1 + x.2 := rfl

/-- The underlying linear map of `prodAddPositiveLinearMap` is `fst + snd`. -/
@[simp, grind =]
lemma prodAddPositiveLinearMap_toLinearMap :
    prodAddPositiveLinearMap.toLinearMap =
      _root_.LinearMap.fst ℝ ℝ ℝ + _root_.LinearMap.snd ℝ ℝ ℝ := rfl

/-- Addition `(x, y) ↦ x + y` on `ℝ × ℝ` is a positive linear map that is *not* a Riesz
homomorphism (`(1, 0) ⊔ (0, 1) = (1, 1) ↦ 2 ≠ 1 = 1 ⊔ 1`). -/
theorem not_isRieszHom_prodAddPositiveLinearMap :
    ¬ LinearMap.IsRieszHom prodAddPositiveLinearMap.toLinearMap := by
  intro h
  have h1 := h (1, 0) (0, 1)
  have hsup : ((1, 0) ⊔ (0, 1) : ℝ × ℝ) = (1, 1) := by ext <;> simp
  rw [hsup] at h1
  simp only [prodAddPositiveLinearMap_toLinearMap, _root_.LinearMap.add_apply,
    _root_.LinearMap.fst_apply, _root_.LinearMap.snd_apply] at h1
  norm_num at h1

/-- The kernel of the positive linear map `(x, y) ↦ x + y` on `ℝ × ℝ` is *not* solid:
`|(1, 1)| = |(1, -1)|` with `(1, -1) ∈ ker`, yet `(1, 1) ∉ ker`. -/
theorem not_isSolid_ker_prodAddPositiveLinearMap :
    ¬ LatticeOrderedAddCommGroup.IsSolid
        (_root_.LinearMap.ker prodAddPositiveLinearMap.toLinearMap : Set (ℝ × ℝ)) := by
  intro hsol
  have hmem : ((1 : ℝ), (-1 : ℝ)) ∈
      (_root_.LinearMap.ker prodAddPositiveLinearMap.toLinearMap : Set (ℝ × ℝ)) := by
    rw [SetLike.mem_coe, _root_.LinearMap.mem_ker, prodAddPositiveLinearMap_toLinearMap]; norm_num
  have habs : |((1 : ℝ), (1 : ℝ))| ≤ |((1 : ℝ), (-1 : ℝ))| := by
    have h1 : |((1 : ℝ), (1 : ℝ))| = ((1 : ℝ), (1 : ℝ)) := by ext <;> simp [abs]
    have h2 : |((1 : ℝ), (-1 : ℝ))| = ((1 : ℝ), (1 : ℝ)) := by ext <;> simp [abs]
    rw [h1, h2]
  have hmem2 := hsol hmem habs
  rw [SetLike.mem_coe, _root_.LinearMap.mem_ker, prodAddPositiveLinearMap_toLinearMap] at hmem2
  norm_num at hmem2

/-- Nontrivial positive witness: `LinearMap.fst ℝ ℝ ℝ` is a nonzero Riesz homomorphism between
nontrivial lattice-ordered real vector spaces. -/
theorem LinearMap.exists_nontrivial_isRieszHom :
    ∃ T : (ℝ × ℝ) →ₗ[ℝ] ℝ, T ≠ 0 ∧ LinearMap.IsRieszHom T :=
  ⟨_root_.LinearMap.fst ℝ ℝ ℝ, fun h ↦ by
    have h1 : (1 : ℝ) = 0 := by simpa using _root_.LinearMap.congr_fun h ((1 : ℝ), (0 : ℝ))
    exact one_ne_zero h1, LinearMap.isRieszHom_fst⟩

/-- Nontrivial negative witness: `prodAddPositiveLinearMap` is a positive `ℝ`-linear map on
`ℝ × ℝ` that fails `PaperLib.LinearMap.IsRieszHom` and whose kernel is not solid. -/
theorem LinearMap.exists_nontrivial_not_isRieszHom :
    ∃ T : (ℝ × ℝ) →ₚ[ℝ] ℝ,
      ¬ LinearMap.IsRieszHom T.toLinearMap ∧
        ¬ LatticeOrderedAddCommGroup.IsSolid
            (_root_.LinearMap.ker T.toLinearMap : Set (ℝ × ℝ)) :=
  ⟨prodAddPositiveLinearMap, not_isRieszHom_prodAddPositiveLinearMap,
    not_isSolid_ker_prodAddPositiveLinearMap⟩

end PaperLib
