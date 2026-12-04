module

public import Mathlib.Analysis.Complex.Cardinality
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.RingTheory.Finiteness.Basic

import Mathlib.GroupTheory.CosetCover
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.SetTheory.Cardinal.Pigeonhole

/-!
# Linear Coverings and Subspace Avoidance

Set-theoretic coverings of additive subgroups and submodules by families of substructures satisfy
sharp algebraic and cardinal obstructions:

* **Binary union avoidance** (`PaperLib.AddSubgroup.subset_union`,
  `PaperLib.AddSubgroup.le_or_le_of_subset_union`, `PaperLib.Submodule.subset_union`,
  `PaperLib.Submodule.eq_top_or_eq_top_of_union_eq_univ`): an additive subgroup (not necessarily
  abelian) or left submodule over any ring is contained in the union of two substructures if and
  only if it is contained in one of them.
* **Vandermonde moment-curve spanning and Khare--Clark infinite-cardinal subspace avoidance**
  (`PaperLib.Submodule.span_range_le_of_injective_sum_pow_smul_mem`,
  `PaperLib.Submodule.exists_le_of_fg_of_subset_iUnion_of_card_lt`,
  `PaperLib.Submodule.exists_le_of_fg_of_subset_iUnion_of_card_lt'`,
  `PaperLib.Submodule.exists_mem_forall_notMem_of_fg_of_card_lt`,
  `PaperLib.Submodule.exists_eq_top_of_finite_of_iUnion_eq_univ_of_card_lt`,
  `PaperLib.Submodule.exists_eq_top_of_finite_of_iUnion_eq_univ_of_card_lt'`,
  `PaperLib.Submodule.exists_forall_notMem_of_finite_of_forall_ne_top_of_card_lt`,
  `PaperLib.Module.Dual.exists_forall_ne_zero_of_finite_of_card_lt`): a finitely generated subspace
  `V` over an infinite field `K` cannot be covered by fewer than `#K` subspaces without lying
  wholly inside one of them, with no cofinality restriction on `#K`.
* **Finite and countable specializations**
  (`PaperLib.Submodule.exists_le_of_subset_iUnion_of_finite`, `PaperLib.Cardinal.mk_nat_lt_mk_real`,
  `PaperLib.Cardinal.mk_nat_lt_mk_complex`,
  `PaperLib.Submodule.exists_le_of_fg_of_subset_iUnion_of_countable`,
  `PaperLib.Submodule.exists_eq_top_of_finite_of_iUnion_eq_univ_of_countable`,
  `PaperLib.Submodule.exists_le_of_fg_of_subset_iUnion_real`,
  `PaperLib.Submodule.exists_eq_top_of_finite_of_iUnion_eq_univ_real`,
  `PaperLib.Submodule.exists_le_of_fg_of_subset_iUnion_complex`,
  `PaperLib.Submodule.exists_eq_top_of_finite_of_iUnion_eq_univ_complex`): finite-index union
  avoidance over arbitrary infinite division rings (without finite generation) and countable
  subspace avoidance over uncountable fields, `ℝ`, and `ℂ`.
* **Sharpness witnesses** (`PaperLib.Finsupp.iUnion_supported_range_eq_univ`,
  `PaperLib.Finsupp.supported_range_ne_top`,
  `PaperLib.Submodule.iUnion_supported_range_complex_sharp`, `PaperLib.Submodule.planarLineCover`,
  `PaperLib.Submodule.iUnion_planarLineCover_eq_univ`, `PaperLib.Submodule.planarLineCover_ne_top`,
  `PaperLib.Submodule.planarLineCover_infinite_sharp`,
  `PaperLib.Submodule.planarLineCover_complex_sharp`): `ℕ →₀ ℂ` is covered by countably many proper
  coordinate subspaces despite `#ℕ < #ℂ` (showing `V.FG` / `Module.Finite` is essential), while
  `ℂ × ℂ` is covered by `#(Option ℂ) = #ℂ` proper lines (showing `#ι < #K` is sharp).

## Main declarations

* `PaperLib.AddSubgroup.subset_union`, `PaperLib.AddSubgroup.le_or_le_of_subset_union`: binary
  subgroup union avoidance.
* `PaperLib.Submodule.subset_union`, `PaperLib.Submodule.eq_top_or_eq_top_of_union_eq_univ`: binary
  submodule union characterization and ambient union corollary.
* `PaperLib.Submodule.span_range_le_of_injective_sum_pow_smul_mem`: Vandermonde moment-curve
  spanning over an arbitrary field.
* `PaperLib.Submodule.exists_le_of_fg_of_subset_iUnion_of_card_lt`,
  `PaperLib.Submodule.exists_le_of_fg_of_subset_iUnion_of_card_lt'`,
  `PaperLib.Submodule.exists_mem_forall_notMem_of_fg_of_card_lt`,
  `PaperLib.Submodule.exists_eq_top_of_finite_of_iUnion_eq_univ_of_card_lt`,
  `PaperLib.Submodule.exists_eq_top_of_finite_of_iUnion_eq_univ_of_card_lt'`,
  `PaperLib.Submodule.exists_forall_notMem_of_finite_of_forall_ne_top_of_card_lt`,
  `PaperLib.Module.Dual.exists_forall_ne_zero_of_finite_of_card_lt`: Khare--Clark infinite-cardinal
  subspace covering, vector avoidance, and dual functional nonvanishing.
* `PaperLib.Submodule.exists_le_of_subset_iUnion_of_finite`,
  `PaperLib.Cardinal.mk_nat_lt_mk_real`, `PaperLib.Cardinal.mk_nat_lt_mk_complex`,
  `PaperLib.Submodule.exists_le_of_fg_of_subset_iUnion_of_countable`,
  `PaperLib.Submodule.exists_eq_top_of_finite_of_iUnion_eq_univ_of_countable`,
  `PaperLib.Submodule.exists_le_of_fg_of_subset_iUnion_real`,
  `PaperLib.Submodule.exists_eq_top_of_finite_of_iUnion_eq_univ_real`,
  `PaperLib.Submodule.exists_le_of_fg_of_subset_iUnion_complex`,
  `PaperLib.Submodule.exists_eq_top_of_finite_of_iUnion_eq_univ_complex`: finite-index and
  countable-index covering specializations.
* `PaperLib.Finsupp.iUnion_supported_range_eq_univ`, `PaperLib.Finsupp.supported_range_ne_top`,
  `PaperLib.Submodule.iUnion_supported_range_complex_sharp`, `PaperLib.Submodule.planarLineCover`,
  `PaperLib.Submodule.planarLineCover_def`, `PaperLib.Submodule.planarLineCover_none`,
  `PaperLib.Submodule.planarLineCover_some`, `PaperLib.Submodule.iUnion_planarLineCover_eq_univ`,
  `PaperLib.Submodule.planarLineCover_ne_top`, `PaperLib.Submodule.planarLineCover_infinite_sharp`,
  `PaperLib.Submodule.planarLineCover_complex_sharp`: infinite-dimensional and equal-cardinality
  sharpness witnesses.
-/

public section

open scoped Cardinal

universe u v w

namespace PaperLib

/-! ### Binary union avoidance for additive subgroups and submodules -/

section BinaryUnion

namespace AddSubgroup

/-- An additive subgroup `H` of a (not necessarily commutative) additive group `G` is contained in
the set-theoretic union of two additive subgroups `K₁` and `K₂` if and only if `H ≤ K₁` or
`H ≤ K₂`. -/
theorem subset_union {G : Type*} [AddGroup G] {H K₁ K₂ : AddSubgroup G} :
    (H : Set G) ⊆ (K₁ : Set G) ∪ (K₂ : Set G) ↔ H ≤ K₁ ∨ H ≤ K₂ :=
  AddSubgroupClass.subset_union

/-- If an additive subgroup `H` of an additive group `G` is contained in the union of two additive
subgroups `K₁` and `K₂`, then `H ≤ K₁` or `H ≤ K₂`. -/
theorem le_or_le_of_subset_union {G : Type*} [AddGroup G] {H K₁ K₂ : AddSubgroup G}
    (h : (H : Set G) ⊆ (K₁ : Set G) ∪ (K₂ : Set G)) : H ≤ K₁ ∨ H ≤ K₂ :=
  subset_union.mp h

/-- An additive group `G` cannot be expressed as the union of two proper additive subgroups: if
`(K₁ : Set G) ∪ (K₂ : Set G) = Set.univ`, then `K₁ = ⊤` or `K₂ = ⊤`. -/
private theorem eq_top_or_eq_top_of_union_eq_univ {G : Type*} [AddGroup G] {K₁ K₂ : AddSubgroup G}
    (h : (K₁ : Set G) ∪ (K₂ : Set G) = Set.univ) : K₁ = ⊤ ∨ K₂ = ⊤ := by
  have hcov : ((⊤ : AddSubgroup G) : Set G) ⊆ (K₁ : Set G) ∪ (K₂ : Set G) :=
    fun x _ ↦ h ▸ Set.mem_univ x
  exact (le_or_le_of_subset_union hcov).imp top_le_iff.mp top_le_iff.mp

end AddSubgroup

namespace Submodule

/-- A submodule `V` of a left module `M` over a ring `R` is contained in the set-theoretic union of
two submodules `W₁` and `W₂` if and only if `V ≤ W₁` or `V ≤ W₂`. -/
theorem subset_union {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {V W₁ W₂ : Submodule R M} :
    (V : Set M) ⊆ (W₁ : Set M) ∪ (W₂ : Set M) ↔ V ≤ W₁ ∨ V ≤ W₂ :=
  AddSubgroupClass.subset_union

/-- A left module `M` over a ring `R` cannot be expressed as the union of two proper submodules: if
`(W₁ : Set M) ∪ (W₂ : Set M) = Set.univ`, then `W₁ = ⊤` or `W₂ = ⊤`. -/
theorem eq_top_or_eq_top_of_union_eq_univ {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {W₁ W₂ : Submodule R M} (h : (W₁ : Set M) ∪ (W₂ : Set M) = Set.univ) : W₁ = ⊤ ∨ W₂ = ⊤ := by
  have hcov : ((⊤ : Submodule R M) : Set M) ⊆ (W₁ : Set M) ∪ (W₂ : Set M) :=
    fun x _ ↦ h ▸ Set.mem_univ x
  exact (subset_union.mp hcov).imp top_le_iff.mp top_le_iff.mp

end Submodule

end BinaryUnion

/-! ### Vandermonde moment curves and Khare--Clark infinite-cardinal subspace avoidance -/

section KhareClark

/-- Universe-polymorphic infinite pigeonhole lemma: any map from an infinite type `α` to an index
type `ι` of strictly smaller lifted cardinality admits an infinite fiber. -/
private lemma exists_infinite_fiber_of_lift_lt {α : Type u} {ι : Type w} [Infinite α]
    (f : α → ι) (hcard : Cardinal.lift.{u} #ι < Cardinal.lift.{w} #α) :
    ∃ i : ι, Infinite (f ⁻¹' {i}) := by
  let f' : ULift.{w} α → ULift.{u} ι := fun x ↦ ULift.up (f x.down)
  have hcard' : #(ULift.{u} ι) < #(ULift.{w} α) := by
    simpa only [Cardinal.mk_uLift] using hcard
  obtain ⟨⟨i⟩, hinf⟩ := Cardinal.exists_infinite_fiber f' hcard'
  refine ⟨i, ?_⟩
  let emb : f' ⁻¹' {ULift.up i} ↪ f ⁻¹' {i} :=
    { toFun := fun z ↦ ⟨z.1.down, congrArg ULift.down z.2⟩
      inj' := by
        rintro ⟨⟨x₁⟩, hx₁⟩ ⟨⟨x₂⟩, hx₂⟩ h
        cases congrArg Subtype.val h
        rfl }
  exact Infinite.of_injective emb emb.injective

namespace Submodule

/-- Vandermonde moment-curve spanning: if `t : Fin d → K` is an injective tuple of scalars in a
field `K` and a subspace `W` of a `K`-vector space `M` contains every moment-curve evaluation
`∑ j : Fin d, t k ^ (j : ℕ) • g j` (`k : Fin d`), then `Submodule.span K (Set.range g) ≤ W`. -/
theorem span_range_le_of_injective_sum_pow_smul_mem {K M : Type*} [Field K] [AddCommGroup M]
    [Module K M] {d : ℕ} (g : Fin d → M) {W : Submodule K M} {t : Fin d → K}
    (ht : Function.Injective t)
    (hW : ∀ k : Fin d, (∑ j : Fin d, t k ^ (j : ℕ) • g j) ∈ W) :
    Submodule.span K (Set.range g) ≤ W := by
  classical
  let A : Matrix (Fin d) (Fin d) K := Matrix.vandermonde t
  have hunit : IsUnit A.det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr ht)
  rw [Submodule.span_le, Set.range_subset_iff]
  intro j₀
  have hmem : (∑ k : Fin d, A⁻¹ j₀ k • ∑ j : Fin d, A k j • g j) ∈ W :=
    W.sum_mem fun k _ ↦ W.smul_mem (A⁻¹ j₀ k) (hW k)
  have heq : (∑ k : Fin d, A⁻¹ j₀ k • ∑ j : Fin d, A k j • g j) = g j₀ := by
    calc
      ∑ k : Fin d, A⁻¹ j₀ k • ∑ j : Fin d, A k j • g j
          = ∑ k : Fin d, ∑ j : Fin d, (A⁻¹ j₀ k * A k j) • g j := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ smul_smul (A⁻¹ j₀ k) (A k j) (g j)
      _ = ∑ j : Fin d, (∑ k : Fin d, A⁻¹ j₀ k * A k j) • g j := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_smul.symm
      _ = ∑ j : Fin d, (A⁻¹ * A) j₀ j • g j := rfl
      _ = ∑ j : Fin d, (1 : Matrix (Fin d) (Fin d) K) j₀ j • g j := by
            rw [Matrix.nonsing_inv_mul A hunit]
      _ = g j₀ := by
            simp [Matrix.one_apply]
  exact heq ▸ hmem

/-- **Khare--Clark infinite-cardinal subspace covering theorem**: if a finitely generated subspace
`V` of a vector space `M` over an infinite field `K` is covered by a family `(W i)_{i : ι}` of
subspaces with `Cardinal.lift #ι < Cardinal.lift #K`, then `V ≤ W i` for some `i : ι`. -/
theorem exists_le_of_fg_of_subset_iUnion_of_card_lt {K : Type u} {M : Type v} {ι : Type w}
    [Field K] [Infinite K] [AddCommGroup M] [Module K M] {V : Submodule K M} (hV : V.FG)
    (W : ι → Submodule K M) (hcov : (V : Set M) ⊆ ⋃ i : ι, (W i : Set M))
    (hcard : Cardinal.lift.{u} #ι < Cardinal.lift.{w} #K) :
    ∃ i : ι, V ≤ W i := by
  classical
  rcases hV with ⟨s, hs⟩
  let e : Fin s.card ≃ s := s.equivFin.symm
  let g : Fin s.card → M := fun j ↦ (e j : M)
  have hrange : Set.range g = (s : Set M) := by
    ext x
    simp only [Set.mem_range, Finset.mem_coe, g]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e j).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  have hspan : Submodule.span K (Set.range g) = V := by rw [hrange, hs]
  let γ : K → M := fun x ↦ ∑ j : Fin s.card, x ^ (j : ℕ) • g j
  have hγV : ∀ x : K, γ x ∈ V := fun x ↦ by
    rw [← hspan]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ (x ^ (j : ℕ)) (Submodule.subset_span ⟨j, rfl⟩)
  choose f hf using fun x : K ↦ Set.mem_iUnion.mp (hcov (hγV x))
  obtain ⟨i, hinf⟩ := exists_infinite_fiber_of_lift_lt f hcard
  let emb := Infinite.natEmbedding (f ⁻¹' {i})
  let t : Fin s.card → K := fun k ↦ (emb k : K)
  have ht_inj : Function.Injective t :=
    Subtype.val_injective.comp (emb.injective.comp Fin.val_injective)
  have ht_mem : ∀ k : Fin s.card, (∑ j : Fin s.card, t k ^ (j : ℕ) • g j) ∈ W i := by
    intro k
    have hfk : f (t k) = i := (emb k).2
    simpa only [γ, hfk, SetLike.mem_coe] using hf (t k)
  exact ⟨i, hspan ▸ span_range_le_of_injective_sum_pow_smul_mem g ht_inj ht_mem⟩

/-- Same-universe specialization of
`PaperLib.Submodule.exists_le_of_fg_of_subset_iUnion_of_card_lt`: if `V.FG`,
`(V : Set M) ⊆ ⋃ i : ι, W i`, and `#ι < #K` over an infinite field `K`, then `V ≤ W i` for some
`i : ι`. -/
theorem exists_le_of_fg_of_subset_iUnion_of_card_lt' {K : Type u} {M : Type v} {ι : Type u}
    [Field K] [Infinite K] [AddCommGroup M] [Module K M] {V : Submodule K M} (hV : V.FG)
    (W : ι → Submodule K M) (hcov : (V : Set M) ⊆ ⋃ i : ι, (W i : Set M))
    (hcard : #ι < #K) :
    ∃ i : ι, V ≤ W i :=
  exists_le_of_fg_of_subset_iUnion_of_card_lt hV W hcov
    (by simpa only [Cardinal.lift_id] using hcard)

/-- Contrapositive subspace-avoidance form of
`PaperLib.Submodule.exists_le_of_fg_of_subset_iUnion_of_card_lt`: if `V` is a finitely generated
subspace over an infinite field `K`, `Cardinal.lift #ι < Cardinal.lift #K`, and no `W i` contains
`V`, then some vector `v ∈ V` avoids every `W i` simultaneously. -/
theorem exists_mem_forall_notMem_of_fg_of_card_lt {K : Type u} {M : Type v} {ι : Type w}
    [Field K] [Infinite K] [AddCommGroup M] [Module K M] {V : Submodule K M} (hV : V.FG)
    (W : ι → Submodule K M) (hnot : ∀ i : ι, ¬ V ≤ W i)
    (hcard : Cardinal.lift.{u} #ι < Cardinal.lift.{w} #K) :
    ∃ v ∈ V, ∀ i : ι, v ∉ W i := by
  by_contra h
  push Not at h
  have hcov : (V : Set M) ⊆ ⋃ i : ι, (W i : Set M) :=
    fun v hv ↦ Set.mem_iUnion.mpr (h v hv)
  obtain ⟨i, hi⟩ := exists_le_of_fg_of_subset_iUnion_of_card_lt hV W hcov hcard
  exact hnot i hi

/-- Global finite-dimensional covering theorem: a finite-dimensional vector space `M` over an
infinite field `K` cannot be covered by a family `(W i)_{i : ι}` of proper subspaces with
`Cardinal.lift #ι < Cardinal.lift #K`. -/
theorem exists_eq_top_of_finite_of_iUnion_eq_univ_of_card_lt {K : Type u} {M : Type v} {ι : Type w}
    [Field K] [Infinite K] [AddCommGroup M] [Module K M] [Module.Finite K M]
    (W : ι → Submodule K M) (hcov : (⋃ i : ι, (W i : Set M)) = Set.univ)
    (hcard : Cardinal.lift.{u} #ι < Cardinal.lift.{w} #K) :
    ∃ i : ι, W i = ⊤ := by
  have hcov' : ((⊤ : Submodule K M) : Set M) ⊆ ⋃ i : ι, (W i : Set M) :=
    fun x _ ↦ hcov ▸ Set.mem_univ x
  obtain ⟨i, hi⟩ :=
    exists_le_of_fg_of_subset_iUnion_of_card_lt Module.Finite.fg_top W hcov' hcard
  exact ⟨i, top_le_iff.mp hi⟩

/-- Same-universe specialization of
`PaperLib.Submodule.exists_eq_top_of_finite_of_iUnion_eq_univ_of_card_lt` for `K` and `ι` in
`Type u` satisfying `#ι < #K`. -/
theorem exists_eq_top_of_finite_of_iUnion_eq_univ_of_card_lt' {K : Type u} {M : Type v}
    {ι : Type u} [Field K] [Infinite K] [AddCommGroup M] [Module K M] [Module.Finite K M]
    (W : ι → Submodule K M) (hcov : (⋃ i : ι, (W i : Set M)) = Set.univ) (hcard : #ι < #K) :
    ∃ i : ι, W i = ⊤ :=
  exists_eq_top_of_finite_of_iUnion_eq_univ_of_card_lt W hcov
    (by simpa only [Cardinal.lift_id] using hcard)

/-- Global finite-dimensional avoidance theorem: if `M` is finite-dimensional over an infinite
field `K`, `Cardinal.lift #ι < Cardinal.lift #K`, and every `W i` is a proper subspace of `M`, then
there exists `x : M` avoiding every `W i`. -/
theorem exists_forall_notMem_of_finite_of_forall_ne_top_of_card_lt {K : Type u} {M : Type v}
    {ι : Type w} [Field K] [Infinite K] [AddCommGroup M] [Module K M] [Module.Finite K M]
    (W : ι → Submodule K M) (hne : ∀ i : ι, W i ≠ ⊤)
    (hcard : Cardinal.lift.{u} #ι < Cardinal.lift.{w} #K) :
    ∃ x : M, ∀ i : ι, x ∉ W i := by
  obtain ⟨x, -, hx⟩ := exists_mem_forall_notMem_of_fg_of_card_lt Module.Finite.fg_top W
    (fun i hle ↦ hne i (top_le_iff.mp hle)) hcard
  exact ⟨x, hx⟩

end Submodule

namespace Module.Dual

/-- Simultaneous nonvanishing of linear functionals: on a finite-dimensional vector space `M` over
an infinite field `K`, any family `(f i)_{i : ι}` of nonzero linear functionals with
`Cardinal.lift #ι < Cardinal.lift #K` admits a single vector `x : M` on which every `f i` is
nonzero. -/
theorem exists_forall_ne_zero_of_finite_of_card_lt {K : Type u} {M : Type v} {ι : Type w}
    [Field K] [Infinite K] [AddCommGroup M] [Module K M] [Module.Finite K M]
    (f : ι → _root_.Module.Dual K M) (hf : ∀ i : ι, f i ≠ 0)
    (hcard : Cardinal.lift.{u} #ι < Cardinal.lift.{w} #K) :
    ∃ x : M, ∀ i : ι, f i x ≠ 0 := by
  have hker : ∀ i : ι, LinearMap.ker (f i) ≠ ⊤ := fun i htop ↦
    hf i (LinearMap.ker_eq_top.mp htop)
  obtain ⟨x, hx⟩ :=
    Submodule.exists_forall_notMem_of_finite_of_forall_ne_top_of_card_lt
      (fun i ↦ LinearMap.ker (f i)) hker hcard
  exact ⟨x, fun i hzero ↦ hx i hzero⟩

end Module.Dual

end KhareClark

/-! ### Finite and countable covering specializations over uncountable fields, `ℝ`, and `ℂ` -/

section CountableAndFiniteCovers

namespace Submodule

/-- Over an arbitrary infinite division ring `K`, a submodule `V` (without any finite-generation
hypothesis) contained in a finite union `⋃ i : ι, W i` of submodules is contained in one of them. -/
theorem exists_le_of_subset_iUnion_of_finite {K M ι : Type*} [DivisionRing K] [Infinite K]
    [AddCommGroup M] [Module K M] [Finite ι] {V : Submodule K M} (W : ι → Submodule K M)
    (hcov : (V : Set M) ⊆ ⋃ i : ι, (W i : Set M)) :
    ∃ i : ι, V ≤ W i := by
  have hcovV : (⋃ i : ι, ((W i).comap V.subtype : Set V)) = Set.univ := by
    ext ⟨v, hv⟩
    simp only [Set.mem_iUnion, SetLike.mem_coe, Submodule.mem_comap, Submodule.subtype_apply,
      Set.mem_univ, iff_true]
    exact Set.mem_iUnion.mp (hcov hv)
  obtain ⟨i, hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hcovV
  refine ⟨i, fun v hv ↦ ?_⟩
  have hmem : (⟨v, hv⟩ : V) ∈ (W i).comap V.subtype := by
    rw [hi]
    trivial
  exact hmem

end Submodule

namespace Cardinal

/-- The cardinality of `ℕ` is strictly smaller than the cardinality of `ℝ` (`ℵ₀ < 𝔠`). -/
theorem mk_nat_lt_mk_real : (#ℕ : _root_.Cardinal) < #ℝ := by
  rw [_root_.Cardinal.mk_nat, _root_.Cardinal.mk_real]
  exact _root_.Cardinal.aleph0_lt_continuum

/-- The cardinality of `ℕ` is strictly smaller than the cardinality of `ℂ` (`ℵ₀ < 𝔠`). -/
theorem mk_nat_lt_mk_complex : (#ℕ : _root_.Cardinal) < #ℂ := by
  rw [_root_.Cardinal.mk_nat, _root_.Cardinal.mk_complex]
  exact _root_.Cardinal.aleph0_lt_continuum

end Cardinal

namespace Submodule

/-- Over an uncountable field `K`, any finitely generated subspace `V` covered by a countable
family `(W i)_{i : ι}` of subspaces satisfies `V ≤ W i` for some `i : ι`. -/
theorem exists_le_of_fg_of_subset_iUnion_of_countable {K : Type u} {M : Type v} {ι : Type w}
    [Field K] [Uncountable K] [AddCommGroup M] [Module K M] [Countable ι] {V : Submodule K M}
    (hV : V.FG) (W : ι → Submodule K M) (hcov : (V : Set M) ⊆ ⋃ i : ι, (W i : Set M)) :
    ∃ i : ι, V ≤ W i := by
  have hcard : _root_.Cardinal.lift.{u} #ι < _root_.Cardinal.lift.{w} #K := by
    calc
      _root_.Cardinal.lift.{u} #ι ≤ _root_.Cardinal.lift.{u} (ℵ₀ : _root_.Cardinal.{w}) :=
        _root_.Cardinal.lift_le.mpr _root_.Cardinal.mk_le_aleph0
      _ = ℵ₀ := _root_.Cardinal.lift_aleph0
      _ = _root_.Cardinal.lift.{w} (ℵ₀ : _root_.Cardinal.{u}) := _root_.Cardinal.lift_aleph0.symm
      _ < _root_.Cardinal.lift.{w} #K :=
        _root_.Cardinal.lift_lt.mpr (_root_.Cardinal.aleph0_lt_mk_iff.mpr inferInstance)
  exact exists_le_of_fg_of_subset_iUnion_of_card_lt hV W hcov hcard

/-- Over an uncountable field `K`, a finite-dimensional vector space `M` cannot be covered by a
countable family of proper subspaces. -/
theorem exists_eq_top_of_finite_of_iUnion_eq_univ_of_countable {K : Type u} {M : Type v}
    {ι : Type w} [Field K] [Uncountable K] [AddCommGroup M] [Module K M] [Module.Finite K M]
    [Countable ι] (W : ι → Submodule K M) (hcov : (⋃ i : ι, (W i : Set M)) = Set.univ) :
    ∃ i : ι, W i = ⊤ := by
  have hcov' : ((⊤ : Submodule K M) : Set M) ⊆ ⋃ i : ι, (W i : Set M) :=
    fun x _ ↦ hcov ▸ Set.mem_univ x
  obtain ⟨i, hi⟩ :=
    exists_le_of_fg_of_subset_iUnion_of_countable Module.Finite.fg_top W hcov'
  exact ⟨i, top_le_iff.mp hi⟩

/-- Real countable subspace covering: if a finitely generated `ℝ`-subspace `V` is covered by a
countable family `(W i)_{i : ι}` of `ℝ`-subspaces, then `V ≤ W i` for some `i : ι`. -/
theorem exists_le_of_fg_of_subset_iUnion_real {M : Type v} {ι : Type w} [AddCommGroup M]
    [Module ℝ M] [Countable ι] {V : Submodule ℝ M} (hV : V.FG) (W : ι → Submodule ℝ M)
    (hcov : (V : Set M) ⊆ ⋃ i : ι, (W i : Set M)) :
    ∃ i : ι, V ≤ W i := by
  have hunc : Uncountable ℝ := _root_.Cardinal.aleph0_lt_mk_iff.mp
    (_root_.Cardinal.mk_nat ▸ PaperLib.Cardinal.mk_nat_lt_mk_real)
  exact exists_le_of_fg_of_subset_iUnion_of_countable hV W hcov

/-- Real finite-dimensional countable covering: a finite-dimensional `ℝ`-vector space `M` covered by
a countable family `(W i)_{i : ι}` of `ℝ`-subspaces satisfies `W i = ⊤` for some `i : ι`. -/
theorem exists_eq_top_of_finite_of_iUnion_eq_univ_real {M : Type v} {ι : Type w} [AddCommGroup M]
    [Module ℝ M] [Module.Finite ℝ M] [Countable ι] (W : ι → Submodule ℝ M)
    (hcov : (⋃ i : ι, (W i : Set M)) = Set.univ) :
    ∃ i : ι, W i = ⊤ := by
  have hunc : Uncountable ℝ := _root_.Cardinal.aleph0_lt_mk_iff.mp
    (_root_.Cardinal.mk_nat ▸ PaperLib.Cardinal.mk_nat_lt_mk_real)
  exact exists_eq_top_of_finite_of_iUnion_eq_univ_of_countable W hcov

/-- Complex countable subspace covering: if a finitely generated `ℂ`-subspace `V` is covered by a
countable family `(W i)_{i : ι}` of `ℂ`-subspaces, then `V ≤ W i` for some `i : ι`. -/
theorem exists_le_of_fg_of_subset_iUnion_complex {M : Type v} {ι : Type w} [AddCommGroup M]
    [Module ℂ M] [Countable ι] {V : Submodule ℂ M} (hV : V.FG) (W : ι → Submodule ℂ M)
    (hcov : (V : Set M) ⊆ ⋃ i : ι, (W i : Set M)) :
    ∃ i : ι, V ≤ W i := by
  have hunc : Uncountable ℂ := _root_.Cardinal.aleph0_lt_mk_iff.mp
    (_root_.Cardinal.mk_nat ▸ PaperLib.Cardinal.mk_nat_lt_mk_complex)
  exact exists_le_of_fg_of_subset_iUnion_of_countable hV W hcov

/-- Complex finite-dimensional countable covering: a finite-dimensional `ℂ`-vector space `M` covered
by a countable family `(W i)_{i : ι}` of `ℂ`-subspaces satisfies `W i = ⊤` for some `i : ι`. -/
theorem exists_eq_top_of_finite_of_iUnion_eq_univ_complex {M : Type v} {ι : Type w} [AddCommGroup M]
    [Module ℂ M] [Module.Finite ℂ M] [Countable ι] (W : ι → Submodule ℂ M)
    (hcov : (⋃ i : ι, (W i : Set M)) = Set.univ) :
    ∃ i : ι, W i = ⊤ := by
  have hunc : Uncountable ℂ := _root_.Cardinal.aleph0_lt_mk_iff.mp
    (_root_.Cardinal.mk_nat ▸ PaperLib.Cardinal.mk_nat_lt_mk_complex)
  exact exists_eq_top_of_finite_of_iUnion_eq_univ_of_countable W hcov

end Submodule

end CountableAndFiniteCovers

/-! ### Sharpness witnesses: infinite dimension and equal cardinality -/

section Sharpness

namespace Finsupp

/-- Every finitely supported sequence `ℕ →₀ M` over a semiring `R` belongs to
`Finsupp.supported M R (Finset.range n : Set ℕ)` for sufficiently large `n : ℕ`. -/
theorem iUnion_supported_range_eq_univ {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] :
    (⋃ n : ℕ, (_root_.Finsupp.supported M R (Finset.range n : Set ℕ) : Set (ℕ →₀ M))) =
      Set.univ := by
  ext f
  simp only [Set.mem_iUnion, SetLike.mem_coe, _root_.Finsupp.mem_supported, Set.mem_univ, iff_true]
  refine ⟨f.support.sup id + 1, fun k hk ↦ ?_⟩
  simp only [Finset.coe_range, Set.mem_Iio]
  exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)

/-- When `M` is nontrivial, each prefix coordinate submodule
`Finsupp.supported M R (Finset.range n : Set ℕ)` is a proper submodule of `ℕ →₀ M`. -/
theorem supported_range_ne_top {R M : Type*} [Semiring R] [AddCommMonoid M] [Nontrivial M]
    [Module R M] (n : ℕ) :
    _root_.Finsupp.supported M R (Finset.range n : Set ℕ) ≠ ⊤ := by
  classical
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  intro htop
  have hmem : _root_.Finsupp.single n m ∈ _root_.Finsupp.supported M R (Finset.range n : Set ℕ) :=
    by
      rw [htop]
      trivial
  have hn : n ∈ (Finset.range n : Set ℕ) :=
    hmem (_root_.Finsupp.mem_support_iff.mpr (by simp [hm]))
  simp at hn

end Finsupp

namespace Submodule

/-- Sharpness of finite generation (`V.FG` / `Module.Finite`) in Khare--Clark: `ℕ →₀ ℂ` is covered
by the `ℕ`-indexed family `n ↦ Finsupp.supported ℂ ℂ (Finset.range n : Set ℕ)` with `#ℕ < #ℂ`, yet
no subspace in the family equals `⊤`. -/
theorem iUnion_supported_range_complex_sharp :
    (#ℕ : _root_.Cardinal) < #ℂ ∧
      (⋃ n : ℕ, (_root_.Finsupp.supported ℂ ℂ (Finset.range n : Set ℕ) : Set (ℕ →₀ ℂ))) =
        Set.univ ∧
      ∀ n : ℕ, _root_.Finsupp.supported ℂ ℂ (Finset.range n : Set ℕ) ≠ ⊤ :=
  ⟨PaperLib.Cardinal.mk_nat_lt_mk_complex, PaperLib.Finsupp.iUnion_supported_range_eq_univ,
    PaperLib.Finsupp.supported_range_ne_top⟩

/-- The `Option K`-indexed projective pencil of lines in `K × K`, mapping `none` to the vertical
axis `Submodule.span K {(0, 1)}` and `some c` to the line `Submodule.span K {(1, c)}` of slope `c`.
-/
def planarLineCover (K : Type*) [Semiring K] : Option K → Submodule K (K × K)
  | none => Submodule.span K {(0, 1)}
  | some c => Submodule.span K {(1, c)}

/-- Definitional characterization of `PaperLib.Submodule.planarLineCover`. -/
theorem planarLineCover_def (K : Type*) [Semiring K] (i : Option K) :
    planarLineCover K i = Option.elim i (Submodule.span K {(0, 1)})
      (fun c ↦ Submodule.span K {(1, c)}) := by
  cases i <;> rfl

/-- The `none` branch of `PaperLib.Submodule.planarLineCover K` is the vertical axis
`Submodule.span K {(0, 1)}`. -/
@[simp, grind =]
theorem planarLineCover_none (K : Type*) [Semiring K] :
    planarLineCover K none = Submodule.span K {(0, 1)} := by
  rfl

/-- The `some c` branch of `PaperLib.Submodule.planarLineCover K` is the line
`Submodule.span K {(1, c)}` of slope `c`. -/
@[simp, grind =]
theorem planarLineCover_some (K : Type*) [Semiring K] (c : K) :
    planarLineCover K (some c) = Submodule.span K {(1, c)} := by
  rfl

/-- Over any field `K`, the projective pencil `PaperLib.Submodule.planarLineCover K` covers all of
`K × K`. -/
theorem iUnion_planarLineCover_eq_univ (K : Type*) [Field K] :
    (⋃ i : Option K, (planarLineCover K i : Set (K × K))) = Set.univ := by
  ext ⟨x, y⟩
  simp only [Set.mem_iUnion, SetLike.mem_coe, Set.mem_univ, iff_true]
  by_cases hx : x = 0
  · subst hx
    refine ⟨none, ?_⟩
    rw [planarLineCover_none, Submodule.mem_span_singleton]
    exact ⟨y, by simp⟩
  · refine ⟨some (x⁻¹ * y), ?_⟩
    rw [planarLineCover_some, Submodule.mem_span_singleton]
    exact ⟨x, Prod.ext (mul_one x) (mul_inv_cancel_left₀ hx y)⟩

/-- Over any field `K`, every line in `PaperLib.Submodule.planarLineCover K` is a proper subspace
of `K × K`. -/
theorem planarLineCover_ne_top {K : Type*} [Field K] (i : Option K) :
    planarLineCover K i ≠ ⊤ := by
  cases i with
  | none =>
    intro htop
    have hmem : ((1 : K), (0 : K)) ∈ planarLineCover K none := by
      rw [htop]
      trivial
    rw [planarLineCover_none, Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨a, ha⟩
    have h01 : (0 : K) = 1 := by simpa using congrArg Prod.fst ha
    exact zero_ne_one h01
  | some c =>
    intro htop
    have hmem : ((0 : K), (1 : K)) ∈ planarLineCover K (some c) := by
      rw [htop]
      trivial
    rw [planarLineCover_some, Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨a, ha⟩
    have ha0 : a = 0 := by simpa using congrArg Prod.fst ha
    have h01 : (0 : K) = 1 := by simpa [ha0] using congrArg Prod.snd ha
    exact zero_ne_one h01

/-- Over any infinite field `K`, the two-dimensional space `K × K` is covered by the `#K`-sized
family `PaperLib.Submodule.planarLineCover K` of proper lines (`#(Option K) = #K`), demonstrating
sharpness of the strict cardinal bound `#ι < #K`. -/
theorem planarLineCover_infinite_sharp (K : Type u) [Field K] [Infinite K] :
    #(Option K) = #K ∧
      (⋃ i : Option K, (planarLineCover K i : Set (K × K))) = Set.univ ∧
      ∀ i : Option K, planarLineCover K i ≠ ⊤ := by
  refine ⟨?_, iUnion_planarLineCover_eq_univ K, planarLineCover_ne_top⟩
  rw [_root_.Cardinal.mk_option]
  exact _root_.Cardinal.add_one_of_aleph0_le (_root_.Cardinal.aleph0_le_mk K)

/-- Sharpness of `#ι < #K` over `ℂ`: the finite-dimensional space `ℂ × ℂ` is covered by the
`Option ℂ`-indexed pencil `PaperLib.Submodule.planarLineCover ℂ` of proper lines
(`span ℂ {(0, 1)}` together with `span ℂ {(1, c)}` for `c : ℂ`) with `#(Option ℂ) = #ℂ`, yet none
equals `⊤`. -/
theorem planarLineCover_complex_sharp :
    #(Option ℂ) = #ℂ ∧
      (⋃ i : Option ℂ, (planarLineCover ℂ i : Set (ℂ × ℂ))) = Set.univ ∧
      ∀ i : Option ℂ, planarLineCover ℂ i ≠ ⊤ :=
  planarLineCover_infinite_sharp ℂ

end Submodule

end Sharpness

end PaperLib
