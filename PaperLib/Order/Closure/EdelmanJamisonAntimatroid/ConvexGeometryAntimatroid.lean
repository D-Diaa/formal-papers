module

public import PaperLib.Combinatorics.ConvexGeometry.Defs
public import PaperLib.Combinatorics.GraphConvexity.Monophonic
public import PaperLib.Combinatorics.Matroid.Greedoid.Antimatroid
public import PaperLib.Order.Closure.MooreAlgebraic.MooreAlgebraicClosure
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Algebra.Universal.DuallyBrouwerian
import PaperLib.Combinatorics.GraphConvexity.Antimatroid
import PaperLib.Combinatorics.GraphConvexity.ChordalPaths
import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
import PaperLib.Order.Lattice.AntichainBirkhoff
import PaperLib.Order.Lattice.ForbiddenSublattice
import PaperLib.Order.Lattice.ModularHeightTwo
import PaperLib.Order.Lattice.Semidistributive
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Cover
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.Minimal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Anti-Exchange Closures, Convex Geometries, Antimatroids, and Meet-Distributive Lattices
Finite anti-exchange closures, convex geometries, antimatroids, greedy optimization, and
meet-distributive lattices (Edelman, Edelman–Jamison, Farber–Jamison, Korte–Lovász–Schrader)
under standard Lean axioms. Main: `IsAntiExchangeClosure`, `extremePoints`, `lowerCoverInf`,
`antiExchange_and_steinitzExchange_iff_discrete`, `edelmanJamison_extremePoints_kreinMilman`,
`convexGeometryDualAntimatroidEquiv`, `closedsOrderIsoDualAntimatroid`, `finiteConvexClosure`,
`antimatroid_greedy_maxWeight_avoid`, `monophonicClosure`,
`antimatroid_meetDistributiveLattice_iff`, `isAntiExchangeClosure_downClosure`,
`SimplicialEliminationPrefix`, `isAntimatroid_simplicialEliminationPrefix`. 1:1.
-/

public section

namespace PaperLib.Order.PataraiaAntimatroidSikorski

open Function Set

universe u

section AntiExchange

/-- A closure operator `τ` satisfies the *anti-exchange property* (Edelman–Jamison, 1985) if
`x ≠ y`, `x ∉ τ A`, `y ∉ τ A`, and `y ∈ τ (insert x A)` imply `x ∉ τ (insert y A)`. -/
def IsAntiExchangeClosure {α : Type*} (τ : ClosureOperator (Set α)) : Prop :=
  ∀ (A : Set α) ⦃x y : α⦄, x ≠ y → x ∉ τ A → y ∉ τ A → y ∈ τ (insert x A) → x ∉ τ (insert y A)

/-- Definitional equality for `IsAntiExchangeClosure`. -/
theorem isAntiExchangeClosure_def {α : Type*} (τ : ClosureOperator (Set α)) :
    IsAntiExchangeClosure τ = (∀ (A : Set α) ⦃x y : α⦄, x ≠ y → x ∉ τ A → y ∉ τ A →
      y ∈ τ (insert x A) → x ∉ τ (insert y A)) := by rfl

/-- Logical characterization of `IsAntiExchangeClosure`. -/
@[grind =] theorem isAntiExchangeClosure_iff {α : Type*} (τ : ClosureOperator (Set α)) :
    IsAntiExchangeClosure τ ↔ ∀ (A : Set α) ⦃x y : α⦄, x ≠ y → x ∉ τ A → y ∉ τ A →
      y ∈ τ (insert x A) → x ∉ τ (insert y A) := by rfl

/-- Anti-exchange elimination helper. -/
theorem IsAntiExchangeClosure.antiExchange {α : Type*} {τ : ClosureOperator (Set α)}
    (hτ : IsAntiExchangeClosure τ) {A : Set α} {x y : α} (hxy : x ≠ y) (hx : x ∉ τ A)
    (hy : y ∉ τ A) (hyx : y ∈ τ (insert x A)) : x ∉ τ (insert y A) := hτ A hxy hx hy hyx

/-- `IsAntiExchangeClosure τ ∧ τ ∅ = ∅` if and only if `τ.IsConvexGeometry`. -/
theorem isAntiExchangeClosure_and_empty_iff_isConvexGeometry {α : Type*}
    (τ : ClosureOperator (Set α)) : (IsAntiExchangeClosure τ ∧ τ ∅ = ∅) ↔ τ.IsConvexGeometry := by
  refine ⟨fun ⟨hAE, h0⟩ ↦ ClosureOperator.isConvexGeometry_iff.mpr ⟨h0, fun Y hY x y hx hy hxy ↦
      hAE Y hxy.symm (by rwa [hY.closure_eq]) (by rwa [hY.closure_eq])⟩,
    fun hCG ↦ ⟨fun A x y hxy hx hy hyx hxy' ↦ ?_, hCG.closure_empty⟩⟩
  rw [← τ.isQuasiClosureOp.insert_closure_eq A x] at hyx
  rw [← τ.isQuasiClosureOp.insert_closure_eq A y] at hxy'
  exact hCG.antiExchange (τ.isClosed_closure A) hx hy hxy hxy' hyx

/-- Pushforward of a closure operator `τ` along a bijection `e : α ≃ β`. -/
def mapClosureOperator {α β : Type*} (e : α ≃ β) (τ : ClosureOperator (Set α)) :
    ClosureOperator (Set β) :=
  ClosureOperator.mk' (fun B ↦ e '' τ (e ⁻¹' B))
    (fun _ _ hB ↦ Set.image_mono (τ.monotone (Set.preimage_mono hB)))
    (fun _ b hb ↦ ⟨e.symm b, τ.le_closure _ (by simpa using hb), by simp⟩)
    (fun _ ↦ by rw [Set.preimage_image_eq _ e.injective, τ.idempotent])

/-- Application formula for `mapClosureOperator`. -/
@[simp, grind =] theorem mapClosureOperator_apply {α β : Type*} (e : α ≃ β)
    (τ : ClosureOperator (Set α)) (B : Set β) :
    mapClosureOperator e τ B = e '' τ (e ⁻¹' B) := by rw [mapClosureOperator]; rfl

/-- Closed sets of `mapClosureOperator e τ` are preimage-closed under `τ`. -/
theorem isClosed_mapClosureOperator_iff {α β : Type*} (e : α ≃ β) (τ : ClosureOperator (Set α))
    {B : Set β} : (mapClosureOperator e τ).IsClosed B ↔ τ.IsClosed (e ⁻¹' B) := by
  rw [ClosureOperator.isClosed_iff, ClosureOperator.isClosed_iff]
  change mapClosureOperator e τ B = B ↔ τ (e ⁻¹' B) = e ⁻¹' B; rw [mapClosureOperator_apply]
  exact ⟨fun h ↦ (Set.preimage_image_eq _ e.injective).symm.trans (congrArg (e ⁻¹' ·) h),
    fun h ↦ by rw [h, Set.image_preimage_eq _ e.surjective]⟩

/-- Groundedness is preserved under `mapClosureOperator`. -/
theorem mapClosureOperator_empty_eq_empty_iff {α β : Type*} (e : α ≃ β)
    (τ : ClosureOperator (Set α)) :
    mapClosureOperator e τ ∅ = ∅ ↔ τ ∅ = ∅ := by simp [mapClosureOperator_apply]

/-- Transport of `IsAntiExchangeClosure` under `mapClosureOperator`. -/
theorem isAntiExchangeClosure_mapClosureOperator_iff {α β : Type*} (e : α ≃ β)
    (τ : ClosureOperator (Set α)) :
    IsAntiExchangeClosure (mapClosureOperator e τ) ↔ IsAntiExchangeClosure τ := by
  have hmem (z : β) (S : Set β) : z ∈ mapClosureOperator e τ S ↔ e.symm z ∈ τ (e ⁻¹' S) := by
    rw [mapClosureOperator_apply]
    exact ⟨fun ⟨_, hw, hwz⟩ ↦ (e.symm_apply_eq.mpr hwz.symm) ▸ hw,
      fun hz ↦ ⟨e.symm z, hz, e.apply_symm_apply z⟩⟩
  have himg (z : α) (S : Set α) : e z ∈ mapClosureOperator e τ (e '' S) ↔ z ∈ τ S := by
    rw [hmem, e.symm_apply_apply, Set.preimage_image_eq _ e.injective]
  have hins (w : β) (B : Set β) :
      e ⁻¹' insert w B = insert (e.symm w) (e ⁻¹' B) := by ext z; simp [e.eq_symm_apply]
  refine ⟨fun h A x y hxy hx hy hyx hxy' ↦ ?_, fun h B u v huv hu hv hvu huv' ↦ ?_⟩
  · rw [← himg] at hx hy hyx hxy'; rw [Set.image_insert_eq] at hyx hxy'
    exact absurd hxy' (h (e '' A) (fun eq ↦ hxy (e.injective eq)) hx hy hyx)
  · rw [hmem] at hu hv hvu huv'; rw [hins] at hvu huv'
    exact h (e ⁻¹' B) (fun eq ↦ huv (e.symm.injective eq)) hu hv hvu huv'

/-- Transport of `IsAntiExchangeClosure` along any intertwining equivalence `e : α ≃ β`. -/
theorem isAntiExchangeClosure_iff_of_equiv {α β : Type*} (e : α ≃ β)
    {τ₁ : ClosureOperator (Set α)} {τ₂ : ClosureOperator (Set β)}
    (he : ∀ A : Set α, e '' τ₁ A = τ₂ (e '' A)) :
    IsAntiExchangeClosure τ₁ ↔ IsAntiExchangeClosure τ₂ := by
  have hmap : mapClosureOperator e τ₁ = τ₂ := ClosureOperator.ext _ _ fun B ↦ by
    rw [mapClosureOperator_apply, he (e ⁻¹' B), Set.image_preimage_eq _ e.surjective]
  rw [← hmap, isAntiExchangeClosure_mapClosureOperator_iff]

/-- A closure operator `τ` equals `ClosureOperator.id (Set α)` iff `τ A = A` for all `A`. -/
theorem eq_id_iff_forall_apply {α : Type*} (τ : ClosureOperator (Set α)) :
    τ = ClosureOperator.id (Set α) ↔ ∀ A : Set α, τ A = A :=
  ⟨fun h A ↦ by rw [h]; rfl, fun h ↦ ClosureOperator.ext _ _ fun A ↦
    (h A).trans (ClosureOperator.id_apply (α := Set α) A).symm⟩

/-- `ClosureOperator.id (Set α)` satisfies `IsAntiExchangeClosure`. -/
theorem isAntiExchangeClosure_id (α : Type*) :
    IsAntiExchangeClosure (ClosureOperator.id (Set α)) := fun _ _ _ hxy _ hy hyx ↦ by
  simp only [ClosureOperator.id_apply] at hy hyx
  exact absurd ((Set.mem_insert_iff.mp hyx).resolve_left hxy.symm) hy

/-- **Anti-Exchange vs. Steinitz Matroid Exchange Sharp Dichotomy**: on finite `α`, grounded `τ`
satisfies both `IsAntiExchangeClosure τ` and Steinitz exchange iff
`τ = ClosureOperator.id (Set α)`. -/
theorem antiExchange_and_steinitzExchange_iff_discrete {α : Type*} [Finite α]
    (τ : ClosureOperator (Set α)) (h0 : τ ∅ = ∅) :
    (IsAntiExchangeClosure τ ∧ PaperLib.OrderTheory.ClosureModular.HasExchangeProperty τ) ↔
      τ = ClosureOperator.id (Set α) := by classical
  cases nonempty_fintype α
  refine ⟨fun ⟨hAE, hSt⟩ ↦ (eq_id_iff_forall_apply τ).mpr fun A₀ ↦ by_contra fun hA₀ ↦ ?_,
    fun h ↦ h ▸ ⟨isAntiExchangeClosure_id α,
      PaperLib.OrderTheory.ClosureModular.hasExchangeProperty_id⟩⟩
  let S : Finset (Finset α) := Finset.univ.filter fun A : Finset α ↦ τ (A : Set α) ≠ (A : Set α)
  obtain ⟨A, hA_mem, hAmin⟩ := Finset.exists_min_image S Finset.card
    ⟨A₀.toFinite.toFinset, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hA₀⟩⟩
  have hAne_eq : τ (A : Set α) ≠ (A : Set α) := (Finset.mem_filter.mp hA_mem).2
  have hAne : A.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr fun e ↦ hAne_eq (by subst e; simpa using h0)
  obtain ⟨y, hyA⟩ := hAne
  have hA'_eq : τ ((A.erase y : Finset α) : Set α) = ((A.erase y : Finset α) : Set α) :=
    by_contra fun hcon ↦ by
      have := hAmin (A.erase y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcon⟩)
      have := Finset.card_erase_lt_of_mem hyA; omega
  obtain ⟨x, hxcl, hxA⟩ := Set.exists_of_ssubset
    (ssubset_iff_subset_ne.mpr ⟨τ.le_closure _, fun heq ↦ hAne_eq heq.symm⟩)
  have hxA' : x ∉ τ ((A.erase y : Finset α) : Set α) := by
    rw [hA'_eq]; exact fun hm ↦ hxA (Finset.mem_coe.mpr (Finset.erase_subset y A hm))
  have hx_in : x ∈ τ (insert y ((A.erase y : Finset α) : Set α)) := by
    rwa [← Finset.coe_insert, Finset.insert_erase hyA]
  exact absurd hx_in (hAE _ (fun heq ↦ hxA (heq ▸ Finset.mem_coe.mpr hyA)) hxA'
    (by rw [hA'_eq]; exact Finset.notMem_erase y A)
    ((PaperLib.OrderTheory.ClosureModular.hasExchangeProperty_iff.mp hSt) _ x y hx_in hxA'))

end AntiExchange

section KreinMilman

/-- Extreme points of `A : Set α` under `τ`: `{x ∈ A | τ.IsClosed (A \ {x})}`. -/
def extremePoints {α : Type*} (τ : ClosureOperator (Set α)) (A : Set α) : Set α :=
  {x ∈ A | τ.IsClosed (A \ {x})}

/-- Definitional equality for `extremePoints`. -/
theorem extremePoints_def {α : Type*} (τ : ClosureOperator (Set α)) (A : Set α) :
    extremePoints τ A = {x ∈ A | τ.IsClosed (A \ {x})} := by rfl

/-- Membership characterization for `extremePoints`. -/
@[simp, grind =] theorem mem_extremePoints_iff {α : Type*} {τ : ClosureOperator (Set α)}
    {A : Set α} {x : α} : x ∈ extremePoints τ A ↔ x ∈ A ∧ τ.IsClosed (A \ {x}) := by rfl

/-- Every extreme point of `A` belongs to `A`. -/
theorem extremePoints_subset {α : Type*} (τ : ClosureOperator (Set α)) (A : Set α) :
    extremePoints τ A ⊆ A := fun _ hx ↦ (mem_extremePoints_iff.mp hx).1

/-- For a `τ`-closed set `A`, `extremePoints τ A = {x ∈ A | x ∉ τ (A \ {x})}`. -/
theorem extremePoints_eq_diff_of_closed {α : Type*} {τ : ClosureOperator (Set α)}
    {A : Set α} (hA : τ.IsClosed A) : extremePoints τ A = {x ∈ A | x ∉ τ (A \ {x})} := by
  ext x; rw [mem_extremePoints_iff, Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ⟨fun hcl hm ↦ (hcl.closure_eq ▸ hm).2 rfl, fun hnot ↦
    τ.isClosed_iff_closure_le.mpr fun y hy ↦
      ⟨(τ.monotone Set.sdiff_subset |>.trans_eq hA.closure_eq) hy, fun hyx ↦ hnot (hyx ▸ hy)⟩⟩

/-- If `τ S = A` and `S ⊆ A`, then `extremePoints τ A ⊆ S`. -/
theorem extremePoints_subset_of_closure_eq {α : Type*} {τ : ClosureOperator (Set α)}
    {S A : Set α} (hSA : τ S = A) (hsub : S ⊆ A) : extremePoints τ A ⊆ S := fun x hx ↦ by
  rcases mem_extremePoints_iff.mp hx with ⟨hxA, hxcl⟩; by_contra hxS
  exact ((hSA.symm.trans_le ((τ.monotone (Set.subset_sdiff_singleton hsub hxS)).trans_eq
    hxcl.closure_eq)) hxA).2 rfl

/-- **One-point upward extension** for finite anti-exchange closures. -/
theorem upwardExtension_of_isAntiExchange {α : Type*} [Finite α]
    {τ : ClosureOperator (Set α)} (hτ : IsAntiExchangeClosure τ)
    {B A : Set α} (hB : τ.IsClosed B) (hA : τ.IsClosed A) (hBA : B ⊂ A) :
    ∃ x ∈ A \ B, τ.IsClosed (insert x B) := by classical
  cases nonempty_fintype α; obtain ⟨x₀, hx₀⟩ := Set.exists_of_ssubset hBA
  obtain ⟨x, hx_cand, hxmin⟩ := Finset.exists_min_image (A \ B).toFinite.toFinset
    (fun u ↦ (τ (insert u B)).toFinite.toFinset.card) ⟨x₀, (Set.Finite.mem_toFinset _).mpr hx₀⟩
  have hxAB : x ∈ A \ B := (Set.Finite.mem_toFinset _).mp hx_cand
  refine ⟨x, hxAB, τ.isClosed_iff_closure_le.mpr fun y hy ↦ ?_⟩
  by_cases hyB : y ∈ B; · exact Set.mem_insert_of_mem x hyB
  by_cases hyx : y = x; · exact hyx ▸ Set.mem_insert x B
  have hsub : τ (insert y B) ⊆ τ (insert x B) := τ.closure_min (Set.insert_subset hy
    ((Set.subset_insert x B).trans (τ.le_closure (insert x B)))) (τ.isClosed_closure _)
  have hfin := Finset.eq_of_subset_of_card_le
    (fun z hz ↦ (Set.Finite.mem_toFinset _).mpr (hsub ((Set.Finite.mem_toFinset _).mp hz)))
    (hxmin y ((Set.Finite.mem_toFinset _).mpr
      ⟨τ.closure_min (Set.insert_subset hxAB.1 hBA.subset) hA hy, hyB⟩))
  exact absurd hy (hτ B hyx (fun hm ↦ hyB (hB.closure_eq ▸ hm))
    (fun hm ↦ hxAB.2 (hB.closure_eq ▸ hm))
    ((by ext z; simpa using Finset.ext_iff.mp hfin z : τ (insert y B) = τ (insert x B)) ▸
      τ.le_closure _ (Set.mem_insert x B)))

/-- **Combinatorial Krein–Milman Theorem** (Edelman–Jamison, 1985): for finite anti-exchange `τ`
and closed `A`, `τ (extremePoints τ A) = A` and `extremePoints τ A` is the unique minimal
generating subset of `A`. -/
theorem edelmanJamison_extremePoints_kreinMilman {α : Type*} [Finite α]
    {τ : ClosureOperator (Set α)} (hτ : IsAntiExchangeClosure τ) {A : Set α} (hA : τ.IsClosed A) :
    τ (extremePoints τ A) = A ∧ ∀ ⦃S : Set α⦄, S ⊆ A → (τ S = A ↔ extremePoints τ A ⊆ S) := by
  classical
  obtain ⟨Y, ⟨hYA, hτY⟩, hYmin⟩ := exists_minimal_of_wellFoundedLT
    (· ∈ {Y : Set α | Y ⊆ A ∧ τ Y = A}) ⟨A, Set.Subset.rfl, hA.closure_eq⟩
  have hY_ext : Y ⊆ extremePoints τ A := fun y hyY ↦ by
    have hyA : y ∈ A := hYA hyY
    have hynotB : y ∉ τ (Y \ {y}) := fun hyB ↦ ((hYmin ⟨Set.sdiff_subset.trans hYA,
      le_antisymm ((τ.monotone (Set.sdiff_subset.trans hYA)).trans_eq hA.closure_eq)
        (hτY.symm.trans_le (τ.closure_min (fun z hz ↦
          if hzy : z = y then by subst hzy; exact hyB else τ.le_closure _ ⟨hz, hzy⟩)
          (τ.isClosed_closure _)))⟩ Set.sdiff_subset) hyY).2 rfl
    obtain ⟨Z, ⟨hZ_cl, hBZ, hZA, hyZ⟩, hZmax⟩ := exists_maximal_of_wellFoundedGT
      (· ∈ {Z : Set α | τ.IsClosed Z ∧ τ (Y \ {y}) ⊆ Z ∧ Z ⊆ A ∧ y ∉ Z})
      ⟨τ (Y \ {y}), τ.isClosed_closure _, Set.Subset.rfl,
        (τ.monotone (Set.sdiff_subset.trans hYA)).trans_eq hA.closure_eq, hynotB⟩
    obtain ⟨x, hxAZ, hx_cl⟩ := upwardExtension_of_isAntiExchange hτ hZ_cl hA
      (ssubset_iff_subset_ne.mpr ⟨hZA, fun heq ↦ hyZ (heq ▸ hyA)⟩)
    have hxy : x = y := by_contra fun hne ↦ hxAZ.2 ((hZmax ⟨hx_cl,
      hBZ.trans (Set.subset_insert x Z), Set.insert_subset hxAZ.1 hZA, fun hm ↦
      (Set.mem_insert_iff.mp hm).elim (fun e ↦ hne e.symm) hyZ⟩ (Set.subset_insert x Z))
      (Set.mem_insert x Z))
    subst hxy; have hins : insert x Z = A := le_antisymm (Set.insert_subset hxAZ.1 hZA)
      (hτY.symm.trans_le (τ.closure_min (fun z hz ↦ if hzx : z = x then hzx ▸ Set.mem_insert x Z
        else Set.mem_insert_of_mem x (hBZ (τ.le_closure _ ⟨hz, hzx⟩))) hx_cl))
    exact mem_extremePoints_iff.mpr ⟨hyA, by rwa [← hins, Set.insert_sdiff_self_of_notMem hyZ]⟩
  have hkm : τ (extremePoints τ A) = A := le_antisymm
    ((τ.monotone (extremePoints_subset τ A)).trans_eq hA.closure_eq)
    (hτY.symm.trans_le (τ.monotone hY_ext))
  refine ⟨hkm, fun S hSA ↦ ⟨fun h ↦ extremePoints_subset_of_closure_eq h hSA, fun hext ↦
    le_antisymm ((τ.monotone hSA).trans_eq hA.closure_eq) (hkm.symm.trans_le (τ.monotone hext))⟩⟩

/-- Closed extreme-point reconstruction corollary. -/
theorem closure_extremePoints_eq {α : Type*} [Finite α]
    {τ : ClosureOperator (Set α)} (hτ : IsAntiExchangeClosure τ) {A : Set α} (hA : τ.IsClosed A) :
    τ (extremePoints τ A) = A := (edelmanJamison_extremePoints_kreinMilman hτ hA).1

/-- Unique minimal generating set characterization for `extremePoints`. -/
theorem closure_eq_iff_extremePoints_subset {α : Type*} [Finite α]
    {τ : ClosureOperator (Set α)} (hτ : IsAntiExchangeClosure τ) {A S : Set α} (hA : τ.IsClosed A)
    (hSA : S ⊆ A) : τ S = A ↔ extremePoints τ A ⊆ S :=
  (edelmanJamison_extremePoints_kreinMilman hτ hA).2 hSA

/-- Adjoining `x` preserves `τ A` if and only if `x ∈ τ A`. -/
theorem closure_insert_eq_iff_mem_closure {α : Type*} (τ : ClosureOperator (Set α))
    (A : Set α) (x : α) : τ (insert x A) = τ A ↔ x ∈ τ A :=
  ⟨fun h ↦ h ▸ τ.le_closure _ (Set.mem_insert x A), τ.isQuasiClosureOp.insert_eq_self_of_mem⟩

/-- Every extreme point of `τ S` belongs to `S`. -/
theorem mem_of_mem_extremePoints_closure {α : Type*} {τ : ClosureOperator (Set α)}
    {S : Set α} {x : α} (hx : x ∈ extremePoints τ (τ S)) : x ∈ S :=
  extremePoints_subset_of_closure_eq rfl (τ.le_closure S) hx

end KreinMilman

section AntimatroidDuality

private noncomputable def setToComplFinset {α : Type*} [Fintype α] (A : Set α) : Finset α :=
  @Finset.filter α (fun x ↦ x ∉ A) (Classical.decPred _) Finset.univ

@[simp] private theorem mem_setToComplFinset_iff {α : Type*} [Fintype α] (A : Set α) (x : α) :
    x ∈ setToComplFinset A ↔ x ∉ A := by
  simp only [setToComplFinset, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem coe_compl_setToComplFinset {α : Type*} [Fintype α] [DecidableEq α]
    (A : Set α) : (((setToComplFinset A)ᶜ : Finset α) : Set α) = A := by ext x; simp

/-- Complement-dual feasible family of `τ`:
`{F : Finset α | τ.IsClosed ((Fᶜ : Finset α) : Set α)}`. -/
def dualAntimatroidFamily {α : Type*} [Fintype α] [DecidableEq α]
    (τ : ClosureOperator (Set α)) : Set (Finset α) :=
  {F : Finset α | τ.IsClosed ((Fᶜ : Finset α) : Set α)}

/-- Definitional equality for `dualAntimatroidFamily`. -/
theorem dualAntimatroidFamily_def {α : Type*} [Fintype α] [DecidableEq α]
    (τ : ClosureOperator (Set α)) :
    dualAntimatroidFamily τ = {F : Finset α | τ.IsClosed ((Fᶜ : Finset α) : Set α)} := by rfl

/-- Membership characterization for `dualAntimatroidFamily`. -/
@[simp, grind =] theorem mem_dualAntimatroidFamily_iff {α : Type*} [Fintype α] [DecidableEq α]
    {τ : ClosureOperator (Set α)} {F : Finset α} :
    F ∈ dualAntimatroidFamily τ ↔ τ.IsClosed ((Fᶜ : Finset α) : Set α) := by rfl

/-- Complementing closed sets of a grounded anti-exchange closure yields an antimatroid. -/
theorem isAntimatroid_dualAntimatroidFamily {α : Type*} [Fintype α] [DecidableEq α]
    {τ : ClosureOperator (Set α)} (hτ : IsAntiExchangeClosure τ) (h0 : τ ∅ = ∅) :
    PaperLib.Greedoid.IsAntimatroid (Finset.univ : Finset α) (dualAntimatroidFamily τ) := by
  refine ⟨fun _ _ ↦ Finset.subset_univ _, ?_, ?_, fun X Y hX hY ↦ ?_, fun X hX hne ↦ ?_⟩
  · rw [mem_dualAntimatroidFamily_iff, Finset.compl_empty, Finset.coe_univ]; exact τ.isClosed_top
  · rw [mem_dualAntimatroidFamily_iff, Finset.compl_univ, Finset.coe_empty]
    exact τ.isClosed_iff.mpr h0
  · rw [mem_dualAntimatroidFamily_iff] at hX hY ⊢; rw [Finset.compl_union, Finset.coe_inter]
    exact τ.mem_closedSetFamily_iff.mp <| τ.isClosureSpace_closedSetFamily.inter_mem
      (τ.mem_closedSetFamily_iff.mpr hX) (τ.mem_closedSetFamily_iff.mpr hY)
  · rw [mem_dualAntimatroidFamily_iff] at hX
    have hssub : ((Xᶜ : Finset α) : Set α) ⊂ Set.univ := ssubset_iff_subset_ne.mpr
      ⟨Set.subset_univ _, fun heq ↦ let ⟨e, heX⟩ := hne
        (Finset.mem_compl.mp (Finset.mem_coe.mp (heq ▸ Set.mem_univ e))) heX⟩
    obtain ⟨e, he, hcl⟩ := upwardExtension_of_isAntiExchange hτ hX τ.isClosed_top hssub
    refine ⟨e, by_contra fun h ↦ he.2 (Finset.mem_coe.mpr (Finset.mem_compl.mpr h)),
      mem_dualAntimatroidFamily_iff.mpr ?_⟩
    rwa [show (((X.erase e)ᶜ : Finset α) : Set α) = insert e ((Xᶜ : Finset α) : Set α) by
      ext z; simp only [Finset.mem_coe, Finset.mem_compl, Finset.mem_erase, not_and,
        Set.mem_insert_iff]; tauto]

private theorem isClosureSpace_dualClosedSets {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Set (Finset α)} (hA : PaperLib.Greedoid.IsAntimatroid (Finset.univ : Finset α) ℱ) :
    Set.IsClosureSpace {A : Set α | ∃ F ∈ ℱ, ((Fᶜ : Finset α) : Set α) = A} :=
  ⟨⟨∅, hA.empty_mem, by rw [Finset.compl_empty, Finset.coe_univ]⟩,
    fun _ _ ⟨F, hF, hFA⟩ ⟨G, hG, hGB⟩ ↦ ⟨F ∪ G, hA.union_mem hF hG, by
      rw [← hFA, ← hGB, Finset.compl_union, Finset.coe_inter]⟩⟩

/-- Moore closure operator generated by complements of feasible sets in `ℱ`. -/
noncomputable def dualClosureOperator {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Set (Finset α)} (hA : PaperLib.Greedoid.IsAntimatroid (Finset.univ : Finset α) ℱ) :
    ClosureOperator (Set α) := (isClosureSpace_dualClosedSets hA).closureOperator

/-- Closed sets of `dualClosureOperator hA` are complements of sets in `ℱ`. -/
theorem isClosed_dualClosureOperator_iff {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Set (Finset α)} (hA : PaperLib.Greedoid.IsAntimatroid (Finset.univ : Finset α) ℱ)
    {A : Set α} :
    (dualClosureOperator hA).IsClosed A ↔ ∃ F ∈ ℱ, ((Fᶜ : Finset α) : Set α) = A := by
  rw [dualClosureOperator, Set.IsClosureSpace.isClosed_closureOperator_iff]; rfl

/-- `(Fᶜ : Finset α)` is closed under `dualClosureOperator hA` iff `F ∈ ℱ`. -/
theorem isClosed_compl_dualClosureOperator_iff {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Set (Finset α)} (hA : PaperLib.Greedoid.IsAntimatroid (Finset.univ : Finset α) ℱ)
    (F : Finset α) :
    (dualClosureOperator hA).IsClosed ((Fᶜ : Finset α) : Set α) ↔ F ∈ ℱ := by
  rw [isClosed_dualClosureOperator_iff]
  exact ⟨fun ⟨_, hG, hEq⟩ ↦ (compl_inj_iff.mp (Finset.coe_injective hEq)) ▸ hG,
    fun hF ↦ ⟨F, hF, rfl⟩⟩

/-- `dualClosureOperator hA` is grounded (`τ ∅ = ∅`). -/
theorem dualClosureOperator_empty {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Set (Finset α)} (hA : PaperLib.Greedoid.IsAntimatroid (Finset.univ : Finset α) ℱ) :
    dualClosureOperator hA ∅ = ∅ := (dualClosureOperator hA).isClosed_iff.mp <|
  (isClosed_dualClosureOperator_iff hA).mpr ⟨Finset.univ, hA.ground_mem, by simp⟩

/-- `dualClosureOperator hA` satisfies `IsAntiExchangeClosure`. -/
theorem isAntiExchangeClosure_dualClosureOperator {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Set (Finset α)} (hA : PaperLib.Greedoid.IsAntimatroid (Finset.univ : Finset α) ℱ) :
    IsAntiExchangeClosure (dualClosureOperator hA) := by
  refine ((isAntiExchangeClosure_and_empty_iff_isConvexGeometry _).mpr <|
    (ClosureOperator.isConvexGeometry_iff_hasUpwardExtension _).mpr ⟨?_, fun Y hY hYne ↦ ?_⟩).1
  · exact ClosureOperator.mem_closedSetFamily_iff.mpr <|
      (dualClosureOperator hA).isClosed_iff.mpr (dualClosureOperator_empty hA)
  · rw [ClosureOperator.mem_closedSetFamily_iff, isClosed_dualClosureOperator_iff] at hY
    rcases hY with ⟨F, hF, rfl⟩
    have hFne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun e ↦ by subst e; apply hYne; simp
    obtain ⟨e, heF, herase⟩ := hA.exists_erase_mem hF hFne
    refine ⟨e, fun he ↦ (Finset.mem_compl.mp (Finset.mem_coe.mp he)) heF, ?_⟩
    rw [ClosureOperator.mem_closedSetFamily_iff, isClosed_dualClosureOperator_iff]
    exact ⟨F.erase e, herase, by
      ext z; simp only [Finset.mem_coe, Finset.mem_compl, Finset.mem_erase, not_and,
        Set.mem_insert_iff]; tauto⟩

/-- **Complementation Duality Equivalence (Edelman–Jamison, 1985)**: grounded anti-exchange closure
operators on `α` are in bijection with antimatroids on `Finset.univ`. -/
noncomputable def convexGeometryDualAntimatroidEquiv {α : Type*} [Fintype α] [DecidableEq α] :
    {τ : ClosureOperator (Set α) // IsAntiExchangeClosure τ ∧ τ ∅ = ∅} ≃
      {ℱ : Set (Finset α) // PaperLib.Greedoid.IsAntimatroid (Finset.univ : Finset α) ℱ} where
  toFun τ := ⟨dualAntimatroidFamily τ.1, isAntimatroid_dualAntimatroidFamily τ.2.1 τ.2.2⟩
  invFun ℱ := ⟨dualClosureOperator ℱ.2,
    isAntiExchangeClosure_dualClosureOperator ℱ.2, dualClosureOperator_empty ℱ.2⟩
  left_inv τ := Subtype.ext <| ClosureOperator.ext_isClosed _ _ fun A ↦ by
    change (dualClosureOperator (isAntimatroid_dualAntimatroidFamily τ.2.1 τ.2.2)).IsClosed A ↔
      τ.1.IsClosed A; rw [isClosed_dualClosureOperator_iff]
    exact ⟨fun ⟨_, hF, hEq⟩ ↦ hEq ▸ mem_dualAntimatroidFamily_iff.mp hF, fun hA ↦
      ⟨setToComplFinset A, mem_dualAntimatroidFamily_iff.mpr
        (by rwa [coe_compl_setToComplFinset]), coe_compl_setToComplFinset A⟩⟩
  right_inv ℱ := Subtype.ext <| Set.ext fun F ↦ by
    change F ∈ dualAntimatroidFamily (dualClosureOperator ℱ.2) ↔ F ∈ ℱ.1
    rw [mem_dualAntimatroidFamily_iff, isClosed_compl_dualClosureOperator_iff]

/-- Forward application formula for `convexGeometryDualAntimatroidEquiv`. -/
@[simp, grind =] theorem convexGeometryDualAntimatroidEquiv_apply {α : Type*} [Fintype α]
    [DecidableEq α] (τ : {τ : ClosureOperator (Set α) // IsAntiExchangeClosure τ ∧ τ ∅ = ∅}) :
    (convexGeometryDualAntimatroidEquiv τ : Set (Finset α)) = dualAntimatroidFamily τ.1 := by
  rw [convexGeometryDualAntimatroidEquiv]; rfl

/-- Inverse application formula for `convexGeometryDualAntimatroidEquiv`. -/
@[simp, grind =] theorem convexGeometryDualAntimatroidEquiv_symm_apply {α : Type*} [Fintype α]
    [DecidableEq α]
    (ℱ : {ℱ : Set (Finset α) // PaperLib.Greedoid.IsAntimatroid (Finset.univ : Finset α) ℱ}) :
    (convexGeometryDualAntimatroidEquiv.symm ℱ : ClosureOperator (Set α)) =
      dualClosureOperator ℱ.2 := by rw [convexGeometryDualAntimatroidEquiv]; rfl

/-- **Dual Lattice Order-Reversal**: complementation induces an order isomorphism
`τ.1.Closeds ≃o (↥(convexGeometryDualAntimatroidEquiv τ).1)ᵒᵈ`. -/
noncomputable def closedsOrderIsoDualAntimatroid {α : Type*} [Fintype α] [DecidableEq α]
    (τ : {τ : ClosureOperator (Set α) // IsAntiExchangeClosure τ ∧ τ ∅ = ∅}) :
    τ.1.Closeds ≃o (↥(convexGeometryDualAntimatroidEquiv τ).1)ᵒᵈ where
  toFun A := OrderDual.toDual ⟨setToComplFinset (A : Set α), by
    rw [convexGeometryDualAntimatroidEquiv_apply, mem_dualAntimatroidFamily_iff,
      coe_compl_setToComplFinset]; exact A.2⟩
  invFun F := ⟨(((OrderDual.ofDual F).1ᶜ : Finset α) : Set α), mem_dualAntimatroidFamily_iff.mp <|
    by simpa only [convexGeometryDualAntimatroidEquiv_apply] using (OrderDual.ofDual F).2⟩
  left_inv A := Subtype.ext <| by
    simpa only [OrderDual.ofDual_toDual] using coe_compl_setToComplFinset (A : Set α)
  right_inv F := OrderDual.ofDual.injective <| Subtype.ext <| Finset.ext fun x ↦ by
    simp [mem_setToComplFinset_iff]
  map_rel_iff' {A B} := by
    dsimp only [RelIso.coe_fn_mk, Equiv.coe_fn_mk]; rw [OrderDual.toDual_le_toDual]
    change setToComplFinset (B : Set α) ⊆ setToComplFinset (A : Set α) ↔ (A : Set α) ⊆ (B : Set α)
    simp only [Finset.subset_iff, mem_setToComplFinset_iff]
    exact ⟨fun h x hxA ↦ by_contra fun hxB ↦ h hxB hxA, fun h x hxB hxA ↦ hxB (h hxA)⟩

/-- Inverse application formula for `closedsOrderIsoDualAntimatroid`. -/
@[simp] theorem coe_closedsOrderIsoDualAntimatroid_symm_apply {α : Type*} [Fintype α]
    [DecidableEq α] (τ : {τ : ClosureOperator (Set α) // IsAntiExchangeClosure τ ∧ τ ∅ = ∅})
    (F : (↥(convexGeometryDualAntimatroidEquiv τ).1)ᵒᵈ) :
    (((closedsOrderIsoDualAntimatroid τ).symm F : τ.1.Closeds) : Set α) =
      (((OrderDual.ofDual F).1ᶜ : Finset α) : Set α) := by rw [closedsOrderIsoDualAntimatroid]; rfl

end AntimatroidDuality

section GreedyOptimization

/-- **Unique Largest Feasible Subset Lemma**: every `U` has a unique largest feasible `M ⊆ U`. -/
theorem antimatroid_existsUnique_max_feasible_subset {α : Type*} [DecidableEq α]
    {E : Finset α} {ℱ : Set (Finset α)} (hA : PaperLib.Greedoid.IsAntimatroid E ℱ)
    (U : Finset α) :
    ∃! M : Finset α, M ∈ ℱ ∧ M ⊆ U ∧ ∀ ⦃F : Finset α⦄, F ∈ ℱ → F ⊆ U → F ⊆ M := by classical
  let cand : Finset (Finset α) := E.powerset.filter fun F ↦ F ∈ ℱ ∧ F ⊆ U
  have hsup : ∀ S : Finset (Finset α), (∀ F ∈ S, F ∈ ℱ) → S.sup _root_.id ∈ ℱ := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => intro _; simpa using hA.empty_mem
    | insert a s _ ih => intro hs; rw [Finset.sup_insert]
                         exact hA.union_mem (hs a (Finset.mem_insert_self a s))
                           (ih fun b hb ↦ hs b (Finset.mem_insert_of_mem hb))
  refine ⟨cand.sup _root_.id, ⟨hsup cand fun F hF ↦ (Finset.mem_filter.mp hF).2.1,
    Finset.sup_le fun F hF ↦ (Finset.mem_filter.mp hF).2.2,
    fun F hF hFU ↦ Finset.le_sup (f := _root_.id) <|
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hA.subset_ground hF), hF, hFU⟩⟩,
    fun M' ⟨hM', hM'U, hmax'⟩ ↦ Finset.Subset.antisymm (Finset.le_sup (f := _root_.id) <|
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hA.subset_ground hM'), hM', hM'U⟩)
      (hmax' (hsup cand fun F hF ↦ (Finset.mem_filter.mp hF).2.1)
        (Finset.sup_le fun F hF ↦ (Finset.mem_filter.mp hF).2.2))⟩

/-- **Terminal Greedy Augmentation Theorem**: terminal feasible `M ⊆ U` contains every feasible
`F ⊆ U`. -/
theorem antimatroid_terminal_greedy_eq_max_feasible {α : Type*} [DecidableEq α]
    {E U M : Finset α} {ℱ : Set (Finset α)} (hA : PaperLib.Greedoid.IsAntimatroid E ℱ)
    (hM : M ∈ ℱ) (hmax : ∀ e ∈ U \ M, insert e M ∉ ℱ) :
    ∀ ⦃F : Finset α⦄, F ∈ ℱ → F ⊆ U → F ⊆ M := fun F hF hFU ↦ by_contra fun hnot ↦ by
  have hssub : M ⊂ M ∪ F := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_union_left, fun heq ↦ hnot (heq ▸ Finset.subset_union_right)⟩
  obtain ⟨e, he, hins⟩ := hA.isGreedoid.augment hM (hA.union_mem hM hF) (Finset.card_lt_card hssub)
  rcases Finset.mem_sdiff.mp he with ⟨heMF, heM⟩
  exact hmax e (Finset.mem_sdiff.mpr ⟨hFU ((Finset.mem_union.mp heMF).resolve_left heM), heM⟩) hins

/-- **Any-Order Polynomial Greedy Maximization on Antimatroids**. -/
theorem antimatroid_greedy_maxWeight_avoid {α : Type*} [DecidableEq α]
    {E U M : Finset α} {ℱ : Set (Finset α)} (hA : PaperLib.Greedoid.IsAntimatroid E ℱ)
    (w : α → ℝ) (hw : ∀ e ∈ U, 0 ≤ w e) (hM : M ∈ ℱ) (hMU : M ⊆ U)
    (hmax : ∀ e ∈ U \ M, insert e M ∉ ℱ) :
    (∀ ⦃F : Finset α⦄, F ∈ ℱ → F ⊆ U → F ⊆ M ∧ ∑ e ∈ F, w e ≤ ∑ e ∈ M, w e) ∧
      ∃ c : Fin (M.card + 1) → Finset α, c 0 = ∅ ∧ c (Fin.last M.card) = M ∧ (∀ i, c i ∈ ℱ) ∧
        ∀ i : Fin M.card, ∃ e ∈ M \ c i.castSucc, c i.succ = insert e (c i.castSucc) :=
  ⟨fun _ hF hFU ↦ let hFM := antimatroid_terminal_greedy_eq_max_feasible hA hM hmax hF hFU
    ⟨hFM, Finset.sum_le_sum_of_subset_of_nonneg hFM fun e heM _ ↦ hw e (hMU heM)⟩,
   let ⟨c, hc0, hclast, hcmem, _, hcstep⟩ := hA.exists_chain hM; ⟨c, hc0, hclast, hcmem, hcstep⟩⟩

/-- **Dual Convex-Hull / Minimum-Weight Closed Superset Form of Greedy Optimization**. -/
theorem antimatroid_greedy_dual_convexHull_minWeight {α : Type*} [Fintype α] [DecidableEq α]
    {U M : Finset α} {ℱ : Set (Finset α)}
    (hA : PaperLib.Greedoid.IsAntimatroid (Finset.univ : Finset α) ℱ)
    (w : α → ℝ) (hw : ∀ e ∈ U, 0 ≤ w e) (hM : M ∈ ℱ) (hMU : M ⊆ U)
    (hmax : ∀ e ∈ U \ M, insert e M ∉ ℱ) :
    let τ : ClosureOperator (Set α) := (convexGeometryDualAntimatroidEquiv.symm ⟨ℱ, hA⟩).1
    ((Mᶜ : Finset α) : Set α) = τ ((Uᶜ : Finset α) : Set α) ∧
      ∀ K : Finset α, τ.IsClosed (K : Set α) → (Uᶜ : Finset α) ⊆ K →
        (Mᶜ : Finset α) ⊆ K ∧ ∑ e ∈ (Mᶜ : Finset α), w e ≤ ∑ e ∈ K, w e := by classical
  intro τ
  have hτ_eq : τ = dualClosureOperator hA := convexGeometryDualAntimatroidEquiv_symm_apply ⟨ℱ, hA⟩
  have hM_cl : τ.IsClosed ((Mᶜ : Finset α) : Set α) := by
    rw [hτ_eq]; exact (isClosed_compl_dualClosureOperator_iff hA M).mpr hM
  have hU_sub : ((Uᶜ : Finset α) : Set α) ⊆ ((Mᶜ : Finset α) : Set α) := by
    simpa [Finset.coe_subset] using Finset.compl_subset_compl.mpr hMU
  refine ⟨le_antisymm ?_ (τ.closure_min hU_sub hM_cl), fun K hK_cl hUK ↦ ?_⟩
  · let G : Finset α := setToComplFinset (τ ((Uᶜ : Finset α) : Set α))
    have hG_mem : G ∈ ℱ := (isClosed_compl_dualClosureOperator_iff hA G).mp <| by
      rw [coe_compl_setToComplFinset, ← hτ_eq]; exact τ.isClosed_closure _
    have hGU : G ⊆ U := fun x hxG ↦ by_contra fun hxU ↦ (mem_setToComplFinset_iff _ _).mp hxG
      (τ.le_closure _ (Finset.mem_coe.mpr (Finset.mem_compl.mpr hxU)))
    have hGM := antimatroid_terminal_greedy_eq_max_feasible hA hM hmax hG_mem hGU
    intro x hx; by_contra hxτ; exact (Finset.mem_compl.mp (Finset.mem_coe.mp hx))
      (hGM ((mem_setToComplFinset_iff _ _).mpr hxτ))
  · have hKc : Kᶜ ∈ ℱ := (isClosed_compl_dualClosureOperator_iff hA Kᶜ).mp (by rw [← hτ_eq]; simpa)
    have hKc_sub : Kᶜ ⊆ U := by simpa only [compl_compl] using Finset.compl_subset_compl.mpr hUK
    have hMK : Mᶜ ⊆ K := by
      simpa only [compl_compl] using Finset.compl_subset_compl.mpr
        (antimatroid_terminal_greedy_eq_max_feasible hA hM hmax hKc hKc_sub)
    exact ⟨hMK, Finset.sum_le_sum_of_subset_of_nonneg hMK fun e _ h ↦ hw e (hMU (by simpa using h))⟩

/-- Two-element chain antimatroid `{∅, {0}, {0, 1}}` on `Fin 2`. -/
def signedGreedyCounterexampleFamily : Set (Finset (Fin 2)) :=
  {∅, ({0} : Finset (Fin 2)), ({0, 1} : Finset (Fin 2))}

/-- Definitional equality for `signedGreedyCounterexampleFamily`. -/
theorem signedGreedyCounterexampleFamily_def : signedGreedyCounterexampleFamily =
    {∅, ({0} : Finset (Fin 2)), ({0, 1} : Finset (Fin 2))} := by rfl

/-- `signedGreedyCounterexampleFamily` is an antimatroid on `Finset.univ : Finset (Fin 2)`. -/
theorem isAntimatroid_signedGreedyCounterexampleFamily :
    PaperLib.Greedoid.IsAntimatroid (Finset.univ : Finset (Fin 2))
      signedGreedyCounterexampleFamily := by
  refine ⟨fun _ _ ↦ Finset.subset_univ _, Or.inl rfl, Or.inr (Or.inr (by decide)), ?_, ?_⟩
  · rintro X Y (rfl | rfl | rfl) (rfl | rfl | rfl) <;> simp [signedGreedyCounterexampleFamily_def]
  · rintro X (rfl | rfl | rfl) hne
    · exact False.elim (Finset.not_nonempty_empty hne)
    · exact ⟨0, by simp, Or.inl (by decide)⟩
    · exact ⟨1, by simp, Or.inr (Or.inl (by decide))⟩

/-- **Sharpness witness for nonnegative weight hypothesis in antimatroid greedy**. -/
theorem signedGreedy_fails_myopic_forward :
    let w : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 else 10
    (∑ e ∈ ({0, 1} : Finset (Fin 2)), w e = 9) ∧ (∑ e ∈ (∅ : Finset (Fin 2)), w e = 0) ∧
      ∀ e : Fin 2, insert e ∅ ∈ signedGreedyCounterexampleFamily →
        ∑ x ∈ insert e ∅, w x < ∑ x ∈ (∅ : Finset (Fin 2)), w x := by
  intro w; refine ⟨by norm_num [w], by simp, fun e he ↦ ?_⟩; fin_cases e
  · norm_num [w]
  · simp only [signedGreedyCounterexampleFamily_def, Set.mem_insert_iff,
      Set.mem_singleton_iff] at he
    exact False.elim (by revert he; decide)

end GreedyOptimization

section MeetDistributiveLattices

/-- Meet of `x : L` with all its lower covers: `lowerCoverInf x = x ⊓ sInf {y : L | y ⋖ x}`. -/
def lowerCoverInf {L : Type*} [CompleteLattice L] (x : L) : L := x ⊓ sInf {y : L | y ⋖ x}

/-- Definitional equality for `lowerCoverInf`. -/
theorem lowerCoverInf_def {L : Type*} [CompleteLattice L] (x : L) :
    lowerCoverInf x = x ⊓ sInf {y : L | y ⋖ x} := by rfl

/-- `lowerCoverInf x ≤ x` for every `x : L`. -/
theorem lowerCoverInf_le {L : Type*} [CompleteLattice L] (x : L) : lowerCoverInf x ≤ x := by
  rw [lowerCoverInf_def]; exact inf_le_left

/-- If `y ⋖ x`, then `lowerCoverInf x ≤ y`. -/
theorem lowerCoverInf_le_of_covBy {L : Type*} [CompleteLattice L] {y x : L} (hyx : y ⋖ x) :
    lowerCoverInf x ≤ y := by rw [lowerCoverInf_def]; exact inf_le_of_right_le (sInf_le hyx)

/-- A complete lattice `L` is *meet-distributive* if every `Set.Icc (lowerCoverInf x) x` is
distributive and complemented inside `Set.Icc (lowerCoverInf x) x`. -/
def IsMeetDistributiveLattice (L : Type*) [CompleteLattice L] : Prop :=
  ∀ x : L, (∀ a b c : L, a ∈ Set.Icc (lowerCoverInf x) x → b ∈ Set.Icc (lowerCoverInf x) x →
      c ∈ Set.Icc (lowerCoverInf x) x → a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)) ∧
    (∀ a : L, a ∈ Set.Icc (lowerCoverInf x) x →
      ∃ b ∈ Set.Icc (lowerCoverInf x) x, a ⊓ b = lowerCoverInf x ∧ a ⊔ b = x)

/-- Definitional equality for `IsMeetDistributiveLattice`. -/
theorem isMeetDistributiveLattice_def (L : Type*) [CompleteLattice L] :
    IsMeetDistributiveLattice L = (∀ x : L,
      (∀ a b c : L, a ∈ Set.Icc (lowerCoverInf x) x → b ∈ Set.Icc (lowerCoverInf x) x →
        c ∈ Set.Icc (lowerCoverInf x) x → a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)) ∧
      (∀ a : L, a ∈ Set.Icc (lowerCoverInf x) x →
        ∃ b ∈ Set.Icc (lowerCoverInf x) x, a ⊓ b = lowerCoverInf x ∧ a ⊔ b = x)) := by rfl

/-- Logical characterization of `IsMeetDistributiveLattice`. -/
@[grind =] theorem isMeetDistributiveLattice_iff (L : Type*) [CompleteLattice L] :
    IsMeetDistributiveLattice L ↔ ∀ x : L,
      (∀ a b c : L, a ∈ Set.Icc (lowerCoverInf x) x → b ∈ Set.Icc (lowerCoverInf x) x →
        c ∈ Set.Icc (lowerCoverInf x) x → a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)) ∧
      (∀ a : L, a ∈ Set.Icc (lowerCoverInf x) x →
        ∃ b ∈ Set.Icc (lowerCoverInf x) x, a ⊓ b = lowerCoverInf x ∧ a ⊔ b = x) := by rfl

private lemma interval_ops_from_booleanAlgebra {L : Type*} [CompleteLattice L] {l u : L}
    (hlu : l ≤ u) (B : BooleanAlgebra (Set.Icc l u))
    (hle : ∀ a b : Set.Icc l u, @LE.le _ B.toLE a b ↔ a ≤ b) :
    (∀ a b c : L, a ∈ Set.Icc l u → b ∈ Set.Icc l u → c ∈ Set.Icc l u →
      a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)) ∧
    (∀ a : L, a ∈ Set.Icc l u → ∃ b ∈ Set.Icc l u, a ⊓ b = l ∧ a ⊔ b = u) := by
  have hsup (x y : Set.Icc l u) : (B.sup x y).1 = x.1 ⊔ y.1 := le_antisymm
    ((hle _ ⟨x.1 ⊔ y.1, le_sup_of_le_left x.2.1, sup_le x.2.2 y.2.2⟩).mp (@sup_le _
      B.toSemilatticeSup x y _ ((hle _ _).mpr le_sup_left) ((hle _ _).mpr le_sup_right)))
    (sup_le ((hle _ _).mp (@le_sup_left _ B.toSemilatticeSup x y))
      ((hle _ _).mp (@le_sup_right _ B.toSemilatticeSup x y)))
  have hinf (x y : Set.Icc l u) : (B.inf x y).1 = x.1 ⊓ y.1 := le_antisymm
    (le_inf ((hle _ _).mp (@inf_le_left _ B.toSemilatticeInf x y))
      ((hle _ _).mp (@inf_le_right _ B.toSemilatticeInf x y)))
    ((hle ⟨x.1 ⊓ y.1, le_inf x.2.1 y.2.1, inf_le_of_left_le x.2.2⟩ _).mp (@le_inf _
      B.toSemilatticeInf _ x y ((hle _ _).mpr inf_le_left) ((hle _ _).mpr inf_le_right)))
  have hbot : B.bot.1 = l := le_antisymm ((hle _ ⟨l, le_rfl, hlu⟩).mp (B.bot_le _)) B.bot.2.1
  have htop : B.top.1 = u := le_antisymm B.top.2.2 ((hle ⟨u, hlu, le_rfl⟩ _).mp (B.le_top _))
  refine ⟨fun a b c ha hb hc ↦ ?_, fun a ha ↦ ⟨(B.compl ⟨a, ha⟩).1, (B.compl ⟨a, ha⟩).2, ?_, ?_⟩⟩
  · have hid := congrArg Subtype.val (@inf_sup_left _ B.toDistribLattice ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩)
    change (B.inf ⟨a, ha⟩ (B.sup ⟨b, hb⟩ ⟨c, hc⟩)).1 =
      (B.sup (B.inf ⟨a, ha⟩ ⟨b, hb⟩) (B.inf ⟨a, ha⟩ ⟨c, hc⟩)).1 at hid
    rwa [hinf, hsup, hsup, hinf, hinf] at hid
  · have h1 := (hle _ _).mp (B.inf_compl_le_bot ⟨a, ha⟩)
    change (B.inf ⟨a, ha⟩ (B.compl ⟨a, ha⟩)).1 ≤ B.bot.1 at h1; rw [hinf, hbot] at h1
    exact le_antisymm h1 (le_inf ha.1 (B.compl ⟨a, ha⟩).2.1)
  · have h2 := (hle _ _).mp (B.top_le_sup_compl ⟨a, ha⟩)
    change B.top.1 ≤ (B.sup ⟨a, ha⟩ (B.compl ⟨a, ha⟩)).1 at h2; rw [hsup, htop] at h2
    exact le_antisymm (sup_le ha.2 (B.compl ⟨a, ha⟩).2.2) h2

/-- `IsMeetDistributiveLattice L` holds iff every `Set.Icc (lowerCoverInf x) x` admits a
`BooleanAlgebra` structure matching the subtype order. -/
theorem isMeetDistributiveLattice_iff_exists_booleanAlgebra {L : Type*} [CompleteLattice L] :
    IsMeetDistributiveLattice L ↔
      ∀ x : L, ∃ B : BooleanAlgebra (Set.Icc (lowerCoverInf x) x),
        ∀ a b : Set.Icc (lowerCoverInf x) x, @LE.le _ B.toLE a b ↔ a ≤ b := by
  refine ⟨fun hMD x ↦ ?_, fun hB ↦ (isMeetDistributiveLattice_iff L).mpr fun x ↦
    let ⟨B, hle⟩ := hB x; interval_ops_from_booleanAlgebra (lowerCoverInf_le x) B hle⟩
  rcases (isMeetDistributiveLattice_iff L).mp hMD x with ⟨hdist, hcomp⟩
  let bo : BoundedOrder (Set.Icc (lowerCoverInf x) x) :=
    { top := ⟨x, lowerCoverInf_le x, le_rfl⟩, le_top := fun a ↦ a.2.2
      bot := ⟨lowerCoverInf x, le_rfl, lowerCoverInf_le x⟩, bot_le := fun a ↦ a.2.1 }
  let dl : DistribLattice (Set.Icc (lowerCoverInf x) x) :=
    { (inferInstance : Lattice (Set.Icc (lowerCoverInf x) x)) with
      le_sup_inf := fun a b c ↦ by
        change (a.1 ⊔ b.1) ⊓ (a.1 ⊔ c.1) ≤ a.1 ⊔ (b.1 ⊓ c.1)
        rw [hdist (a.1 ⊔ b.1) a.1 c.1 ⟨le_sup_of_le_left a.2.1, sup_le a.2.2 b.2.2⟩ a.2 c.2,
          inf_eq_right.mpr le_sup_left, show (a.1 ⊔ b.1) ⊓ c.1 = (c.1 ⊓ a.1) ⊔ (c.1 ⊓ b.1) by
            rw [inf_comm, hdist c.1 a.1 b.1 c.2 a.2 b.2], ← sup_assoc,
          sup_eq_left.mpr (inf_le_right : c.1 ⊓ a.1 ≤ a.1), inf_comm c.1 b.1] }
  have hcp : @ComplementedLattice (Set.Icc (lowerCoverInf x) x) dl.toLattice bo := ⟨fun a ↦ by
    obtain ⟨b, hb, hinf, hsup⟩ := hcomp a.1 a.2
    exact ⟨⟨b, hb⟩, @IsCompl.mk _ dl.toLattice.toPartialOrder bo _ _
      (fun _ hca hcb ↦ (le_inf (Subtype.coe_le_coe.mpr hca)
        (Subtype.coe_le_coe.mpr hcb)).trans_eq hinf)
      (fun _ hac hbc ↦ hsup.symm.trans_le (sup_le (Subtype.coe_le_coe.mpr hac)
        (Subtype.coe_le_coe.mpr hbc)))⟩⟩
  exact ⟨@DistribLattice.booleanAlgebraOfComplemented _ dl bo hcp, fun _ _ ↦ Iff.rfl⟩

private lemma isMeetDistributiveLattice_of_orderIso {L₁ L₂ : Type*} [CompleteLattice L₁]
    [CompleteLattice L₂] (e : L₁ ≃o L₂) (h : IsMeetDistributiveLattice L₁) :
    IsMeetDistributiveLattice L₂ := by
  have hcov {y x : L₁} : y ⋖ x ↔ e y ⋖ e x :=
    ⟨fun hc ↦ ⟨e.lt_iff_lt.mpr hc.lt, fun z h1 h2 ↦
        hc.2 (by simpa using e.symm.lt_iff_lt.mpr h1) (by simpa using e.symm.lt_iff_lt.mpr h2)⟩,
      fun hc ↦ ⟨e.lt_iff_lt.mp hc.lt, fun z h1 h2 ↦ hc.2 (e.lt_iff_lt.mpr h1) (e.lt_iff_lt.mpr h2)⟩⟩
  have hlci (x : L₁) : e (lowerCoverInf x) = lowerCoverInf (e x) := by
    rw [lowerCoverInf_def, lowerCoverInf_def, map_inf, map_sInf]; congr 2; ext z
    exact ⟨fun ⟨y, hy, hyz⟩ ↦ hyz ▸ hcov.mp hy,
      fun hz ↦ ⟨e.symm z, hcov.mpr (by simpa using hz), e.apply_symm_apply z⟩⟩
  intro y; rcases (isMeetDistributiveLattice_iff L₁).mp h (e.symm y) with ⟨hd, hc⟩
  have hbot : e (lowerCoverInf (e.symm y)) = lowerCoverInf y := by rw [hlci, e.apply_symm_apply]
  have hsymm : lowerCoverInf (e.symm y) = e.symm (lowerCoverInf y) :=
    e.injective (by rw [hbot, e.apply_symm_apply])
  have hmem {a : L₂} (ha : a ∈ Set.Icc (lowerCoverInf y) y) :
      e.symm a ∈ Set.Icc (lowerCoverInf (e.symm y)) (e.symm y) :=
    ⟨hsymm ▸ e.symm.monotone ha.1, e.symm.monotone ha.2⟩
  refine ⟨fun _ _ _ ha hb hc' ↦ ?_, fun a ha ↦ ?_⟩
  · simpa only [map_inf, map_sup, e.apply_symm_apply] using
      congrArg e (hd _ _ _ (hmem ha) (hmem hb) (hmem hc'))
  · obtain ⟨b', hb', hinf, hsup⟩ := hc (e.symm a) (hmem ha)
    exact ⟨e b', ⟨hbot ▸ e.monotone hb'.1, (e.monotone hb'.2).trans (by simp)⟩,
      by simpa only [map_inf, e.apply_symm_apply, hbot] using congrArg e hinf,
      by simpa only [map_sup, e.apply_symm_apply] using congrArg e hsup⟩

/-- Order isomorphisms preserve `IsMeetDistributiveLattice`. -/
theorem isMeetDistributiveLattice_iff_of_orderIso {L₁ L₂ : Type*} [CompleteLattice L₁]
    [CompleteLattice L₂] (e : L₁ ≃o L₂) :
    IsMeetDistributiveLattice L₁ ↔ IsMeetDistributiveLattice L₂ :=
  ⟨isMeetDistributiveLattice_of_orderIso e, isMeetDistributiveLattice_of_orderIso e.symm⟩

private lemma covBy_closeds_iff_sdiff_extremePoint {α : Type*} [Finite α]
    {τ : ClosureOperator (Set α)} (hτ : IsAntiExchangeClosure τ) (B A : τ.Closeds) :
    B ⋖ A ↔ ∃ x ∈ extremePoints τ A.1, B.1 = A.1 \ {x} := by
  constructor
  · intro hBA; obtain ⟨x, hxAB, hxcl⟩ := upwardExtension_of_isAntiExchange hτ B.2 A.2 hBA.lt
    have hB_ins : B < ⟨insert x B.1, hxcl⟩ := lt_of_le_of_ne (Set.subset_insert x B.1) fun heq ↦
      hxAB.2 ((congrArg Subtype.val heq).symm ▸ Set.mem_insert x B.1)
    have hEq := (hBA.eq_or_eq hB_ins.le (Set.insert_subset hxAB.1 hBA.le)).resolve_left hB_ins.ne'
    have hBdiff : B.1 = A.1 \ {x} := by
      rw [← congrArg Subtype.val hEq, Set.insert_sdiff_self_of_notMem hxAB.2]
    exact ⟨x, mem_extremePoints_iff.mpr ⟨hxAB.1, hBdiff ▸ B.2⟩, hBdiff⟩
  · rintro ⟨x, hx, hBdiff⟩
    refine ⟨lt_of_le_of_ne (fun _ hz ↦ (hBdiff ▸ hz).1) fun hEq ↦
      ((hBdiff ▸ ((congrArg Subtype.val hEq).symm ▸ (mem_extremePoints_iff.mp hx).1))).2 rfl,
      fun C hBC hCA ↦ hCA.not_ge fun z hzA ↦ ?_⟩
    obtain ⟨y, hyC, hyB⟩ := Set.exists_of_ssubset (ssubset_iff_subset_ne.mpr
      ⟨hBC.le, Subtype.coe_ne_coe.mpr hBC.ne⟩)
    have hyx : y = x := by_contra fun hne ↦ hyB (hBdiff.symm ▸ ⟨hCA.le hyC, hne⟩)
    exact by_cases (fun hzx : z = x ↦ hzx ▸ hyx ▸ hyC) fun hzx ↦ hBC.le (hBdiff.symm ▸ ⟨hzA, hzx⟩)

/-- In `τ.Closeds` for finite anti-exchange `τ`,
`lowerCoverInf A` equals `A.1 \ extremePoints τ A.1`. -/
theorem coe_lowerCoverInf_closeds_eq {α : Type*} [Finite α]
    {τ : ClosureOperator (Set α)} (hτ : IsAntiExchangeClosure τ) (A : τ.Closeds) :
    ((lowerCoverInf A : τ.Closeds) : Set α) = A.1 \ extremePoints τ A.1 := by
  rw [lowerCoverInf_def, ClosureOperator.coe_inf_closeds]; ext z; simp only [Set.mem_sdiff]
  refine ⟨fun ⟨hzA, hzsInf⟩ ↦ ⟨hzA, fun hzext ↦ ?_⟩, fun ⟨hzA, hznot⟩ ↦ ⟨hzA, ?_⟩⟩
  · have hle : sInf {y : τ.Closeds | y ⋖ A} ≤ ⟨A.1 \ {z}, (mem_extremePoints_iff.mp hzext).2⟩ :=
      sInf_le ((covBy_closeds_iff_sdiff_extremePoint hτ _ A).mpr ⟨z, hzext, rfl⟩)
    exact (hle hzsInf).2 rfl
  · let K : τ.Closeds := ⟨⋂ (B : τ.Closeds) (_ : B ⋖ A), (B : Set α), τ.sInf_isClosed
      fun S ⟨B, hBS⟩ ↦ by
        rw [← hBS]; by_cases hB : B ⋖ A
        · simp only [hB, iInter_true]; exact B.2
        · simp only [hB, iInter_false]; exact τ.isClosed_top⟩
    exact (le_sInf fun B hB _ hz ↦ Set.mem_iInter.mp (Set.mem_iInter.mp hz B) hB :
      K ≤ sInf {B : τ.Closeds | B ⋖ A}) (Set.mem_iInter.mpr fun B ↦ Set.mem_iInter.mpr fun hBA ↦ by
        obtain ⟨x, hxext, hBdiff⟩ := (covBy_closeds_iff_sdiff_extremePoint hτ B A).mp hBA
        exact hBdiff.symm ▸ ⟨hzA, fun heq ↦ hznot (heq ▸ hxext)⟩)

/-- Any subset `S` satisfying `A.1 \ extremePoints τ A.1 ⊆ S ⊆ A.1` is `τ`-closed. -/
theorem isClosed_of_sdiff_extremePoints_subset {α : Type*}
    {τ : ClosureOperator (Set α)} {A : τ.Closeds} {S : Set α}
    (hlo : A.1 \ extremePoints τ A.1 ⊆ S) (hhi : S ⊆ A.1) : τ.IsClosed S := by
  have heq : S = A.1 ∩ ⋂ (x ∈ A.1 \ S), (A.1 \ {x}) := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun hz ↦ ⟨hhi hz, fun _ hx ↦ ⟨hhi hz, fun hzx ↦ hx.2 (hzx ▸ hz)⟩⟩,
      fun ⟨hzA, hzint⟩ ↦ by_contra fun hzS ↦ (hzint z ⟨hzA, hzS⟩).2 rfl⟩
  rw [heq]; refine τ.mem_closedSetFamily_iff.mp <| τ.isClosureSpace_closedSetFamily.inter_mem
    (τ.mem_closedSetFamily_iff.mpr A.2) (τ.mem_closedSetFamily_iff.mpr (τ.sInf_isClosed fun T ⟨x,
      hx⟩ ↦ ?_))
  rw [← hx]; by_cases hxm : x ∈ A.1 \ S
  · simp only [hxm, iInter_true]
    exact by_contra fun hnot ↦ hxm.2 (hlo ⟨hxm.1, fun he ↦ hnot (mem_extremePoints_iff.mp he).2⟩)
  · simp only [hxm, iInter_false]; exact τ.isClosed_top

/-- **Forward direction of Edelman's Theorem**: for finite anti-exchange `τ`, `τ.Closeds` is
meet-distributive. -/
theorem isMeetDistributiveLattice_closeds {α : Type*} [Finite α]
    {τ : ClosureOperator (Set α)} (hτ : IsAntiExchangeClosure τ) :
    IsMeetDistributiveLattice τ.Closeds := by
  rw [isMeetDistributiveLattice_iff]; intro A
  have hcl {B : τ.Closeds} (hB : B ∈ Set.Icc (lowerCoverInf A) A) :
      A.1 \ extremePoints τ A.1 ⊆ B.1 ∧ B.1 ⊆ A.1 :=
    ⟨coe_lowerCoverInf_closeds_eq hτ A ▸ hB.1, hB.2⟩
  refine ⟨fun B C D hB hC hD ↦ Subtype.ext ?_, fun B hB ↦ ?_⟩
  · have hCD : τ.IsClosed (C.1 ∪ D.1) := isClosed_of_sdiff_extremePoints_subset
      ((hcl hC).1.trans Set.subset_union_left) (Set.union_subset (hcl hC).2 (hcl hD).2)
    have hBCD : τ.IsClosed ((B.1 ∩ C.1) ∪ (B.1 ∩ D.1)) := isClosed_of_sdiff_extremePoints_subset
      (Set.subset_inter (hcl hB).1 (hcl hC).1 |>.trans Set.subset_union_left)
      (Set.union_subset (Set.inter_subset_left.trans (hcl hB).2)
        (Set.inter_subset_left.trans (hcl hB).2))
    simp only [ClosureOperator.coe_inf_closeds, ClosureOperator.coe_sup_closeds,
      hCD.closure_eq, hBCD.closure_eq]; exact Set.inter_union_distrib_left B.1 C.1 D.1
  · let B' : τ.Closeds := ⟨(A.1 \ extremePoints τ A.1) ∪ (A.1 \ B.1),
      isClosed_of_sdiff_extremePoints_subset Set.subset_union_left
        (Set.union_subset Set.sdiff_subset Set.sdiff_subset)⟩
    refine ⟨B', ⟨show ((lowerCoverInf A : τ.Closeds) : Set α) ⊆ B'.1 by
          rw [coe_lowerCoverInf_closeds_eq hτ A]; exact Set.subset_union_left,
        Set.union_subset Set.sdiff_subset Set.sdiff_subset⟩, Subtype.ext ?_, Subtype.ext ?_⟩
    · rw [ClosureOperator.coe_inf_closeds, coe_lowerCoverInf_closeds_eq hτ A]
      ext z; simp only [B', Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff]
      exact ⟨fun ⟨hzB, h⟩ ↦ h.elim id fun ⟨_, hnot⟩ ↦ (hnot hzB).elim,
        fun hz ↦ ⟨(hcl hB).1 hz, Or.inl hz⟩⟩
    · rw [ClosureOperator.coe_sup_closeds, show B.1 ∪ B'.1 = A.1 by
          ext z; simp only [B', Set.mem_union, Set.mem_sdiff]
          exact ⟨fun h ↦ h.elim (fun hzB ↦ (hcl hB).2 hzB) (fun h ↦ h.elim And.left And.left),
            fun hzA ↦ by_cases (Or.inl : z ∈ B.1 → _) fun hzB ↦ Or.inr (Or.inr ⟨hzA, hzB⟩)⟩,
        A.2.closure_eq]

private lemma exists_supIrred_of_le_not_le {L : Type*} [CompleteLattice L] [Finite L]
    {b l : L} (hbl : ¬ b ≤ l) : ∃ p : L, SupIrred p ∧ p ≤ b ∧ ¬ p ≤ l := by
  obtain ⟨p, ⟨hpb, hpl⟩, hpmin⟩ := exists_minimal_of_wellFoundedLT
    (fun x : L ↦ x ≤ b ∧ ¬ x ≤ l) ⟨b, le_rfl, hbl⟩
  refine ⟨p, ?_, hpb, hpl⟩; rw [SupIrred, isMin_iff_eq_bot]
  refine ⟨fun hbot ↦ hpl (hbot ▸ bot_le), fun x y hsup ↦ ?_⟩
  by_cases hxl : x ≤ l
  · exact by_cases (fun hyl : y ≤ l ↦ False.elim (hpl (hsup ▸ sup_le hxl hyl))) fun hyl ↦
      Or.inr (le_antisymm (hsup ▸ le_sup_right)
        (hpmin ⟨(hsup ▸ le_sup_right).trans hpb, hyl⟩ (hsup ▸ le_sup_right)))
  · exact Or.inl (le_antisymm (hsup ▸ le_sup_left)
      (hpmin ⟨(hsup ▸ le_sup_left).trans hpb, hxl⟩ (hsup ▸ le_sup_left)))

private lemma supIrred_unique_of_covBy_aux {L : Type*} [CompleteLattice L] [Finite L]
    (hMD : IsMeetDistributiveLattice L) :
    ∀ c a p q : L, a ⋖ c → SupIrred p → p ≤ c → ¬ p ≤ a →
      SupIrred q → q ≤ c → ¬ q ≤ a → p = q := by
  intro c; induction c using WellFoundedLT.induction with
  | ind c ih =>
    intro a p q hac hp hpc hpa hq hqc hqa
    by_cases hpc_eq : p = c
    · subst hpc_eq; exact by_cases (fun h : q = p ↦ h.symm) fun h ↦ False.elim <| hqa
        (hp.eq_uniqueCover_of_covBy hac ▸ hp.lt_iff_le_uniqueCover.mp (lt_of_le_of_ne hqc h))
    by_cases hqc_eq : q = c
    · subst hqc_eq; exact False.elim <| hpa (hq.eq_uniqueCover_of_covBy hac ▸
        hq.lt_iff_le_uniqueCover.mp (lt_of_le_of_ne hpc hpc_eq))
    have hplt : p < c := lt_of_le_of_ne hpc hpc_eq
    let l := lowerCoverInf c; have hla : l ≤ a := lowerCoverInf_le_of_covBy hac
    have ha_mem : a ∈ Set.Icc l c := ⟨hla, hac.le⟩
    rcases (isMeetDistributiveLattice_iff L).mp hMD c with ⟨hdist, hcomp⟩
    obtain ⟨b, hb_mem, hab_inf, hab_sup⟩ := hcomp a ha_mem
    have hbc_lt : b < c := lt_of_le_of_ne hb_mem.2 fun hbc ↦ by
      have hal : a = l := (inf_eq_left.mpr hac.le).symm.trans (hbc ▸ hab_inf)
      have hsup_c : SupIrred c := existsUnique_covBy_iff_supIrred.mp ⟨a, hac, fun d hdc ↦
        (hac.eq_or_eq (hal ▸ lowerCoverInf_le_of_covBy hdc) hdc.le).resolve_right hdc.lt.ne⟩
      exact hpa (hsup_c.eq_uniqueCover_of_covBy hac ▸ hsup_c.lt_iff_le_uniqueCover.mp hplt)
    have hlb_cov : l ⋖ b := by
      refine ⟨lt_of_le_of_ne hb_mem.1 fun hlb ↦ hac.ne ?_, fun x hlx hxb ↦ ?_⟩
      · rw [← sup_eq_left.mpr hla, hlb, hab_sup]
      · have hx_mem : x ∈ Set.Icc l c := ⟨hlx.le, hxb.le.trans hb_mem.2⟩
        rcases hac.eq_or_eq le_sup_left (sup_le hac.le hx_mem.2) with hax | hax
        · exact hlx.not_ge ((le_inf (le_sup_right.trans_eq hax) hxb.le).trans_eq hab_inf)
        · have hbx : b = x := (inf_eq_left.mpr hb_mem.2).symm.trans <| by
            rw [← hax, hdist b a x hb_mem ha_mem hx_mem, inf_comm b a, hab_inf,
              inf_eq_right.mpr hxb.le, sup_eq_right.mpr hlx.le]
          exact hxb.ne hbx.symm
    obtain ⟨r, hr, hrb, hrl⟩ := exists_supIrred_of_le_not_le hlb_cov.lt.not_ge
    have hle_b (s : L) (hs : SupIrred s) (hslt : s < c) (hsa : ¬ s ≤ a) : s ≤ b := by
      obtain ⟨m, ⟨hsm, hmc⟩, hmmax⟩ := exists_maximal_of_wellFoundedGT
        (fun z : L ↦ s ≤ z ∧ z < c) ⟨s, le_rfl, hslt⟩; let c₁ : L := l ⊔ s
      have hc₁_lt : c₁ < c := (sup_le (lowerCoverInf_le_of_covBy ⟨hmc, fun z hmz hzc ↦
        hmz.not_ge (hmmax ⟨hsm.trans hmz.le, hzc⟩ hmz.le)⟩) hsm).trans_lt hmc
      have hc₁_mem : c₁ ∈ Set.Icc l c := ⟨le_sup_left, hc₁_lt.le⟩
      have hbc₁ : b ≤ c₁ := by
        have h := hdist b a c₁ hb_mem ha_mem hc₁_mem
        rw [(hac.eq_or_eq le_sup_left (sup_le hac.le hc₁_lt.le)).resolve_left
          fun h' ↦ hsa (le_sup_right.trans (le_sup_right.trans_eq h')), inf_eq_left.mpr hb_mem.2,
          inf_comm b a, hab_inf, sup_eq_right.mpr (le_inf hb_mem.1 le_sup_left)] at h
        exact h.le.trans inf_le_right
      have huc₁_cov : c₁ ⊓ a ⋖ c₁ := by
        refine ⟨lt_of_le_of_ne inf_le_left fun heq ↦ hsa ((le_sup_right : s ≤ c₁).trans_eq heq.symm
          |>.trans inf_le_right), fun y huy hyc₁ ↦ ?_⟩
        have hy_mem : y ∈ Set.Icc l c := ⟨(le_inf hc₁_mem.1 hla).trans huy.le, hyc₁.le.trans
          hc₁_mem.2⟩
        have hby_eq : b ⊓ y = b := by_contra fun hne ↦ by
          have hby_l : b ⊓ y = l :=
            (hlb_cov.eq_or_eq (le_inf hb_mem.1 hy_mem.1) inf_le_left).resolve_right hne
          rcases hac.eq_or_eq le_sup_left (sup_le hac.le hy_mem.2) with hya | hya
          · exact huy.not_ge (le_inf hyc₁.le (le_sup_right.trans_eq hya))
          · exact hlb_cov.lt.ne ((inf_eq_left.mpr hb_mem.2).symm.trans <| by
              rw [← hya, hdist b a y hb_mem ha_mem hy_mem, inf_comm b a, hab_inf, hby_l,
                sup_idem]).symm
        have hdist2 := hdist c₁ b a hc₁_mem hb_mem ha_mem
        rw [sup_comm b a, hab_sup, inf_eq_left.mpr hc₁_mem.2, inf_eq_right.mpr hbc₁] at hdist2
        exact hyc₁.not_ge (hdist2.trans_le (sup_le (hby_eq ▸ inf_le_right) huy.le))
      exact (ih c₁ hc₁_lt (c₁ ⊓ a) s r huc₁_cov hs le_sup_right (fun h ↦ hsa (h.trans inf_le_right))
        hr (hrb.trans hbc₁) (fun h ↦ hrl ((le_inf (h.trans inf_le_right) hrb).trans_eq hab_inf)))
        ▸ hrb
    exact ih b hbc_lt l p q hlb_cov hp (hle_b p hp hplt hpa) (fun h ↦ hpa (h.trans hla))
      hq (hle_b q hq (lt_of_le_of_ne hqc hqc_eq) hqa) (fun h ↦ hqa (h.trans hla))

/-- **Unique Join-Irreducible Covering Lemma** (Edelman, 1980). -/
theorem existsUnique_supIrred_of_covBy {L : Type*} [CompleteLattice L] [Finite L]
    (hMD : IsMeetDistributiveLattice L) {a c : L} (hac : a ⋖ c) :
    ∃! p : L, SupIrred p ∧ p ≤ c ∧ ¬ p ≤ a := by
  obtain ⟨p, hp, hpc, hpa⟩ := exists_supIrred_of_le_not_le hac.lt.not_ge
  exact ⟨p, ⟨hp, hpc, hpa⟩, fun q ⟨hq, hqc, hqa⟩ ↦
    (supIrred_unique_of_covBy_aux hMD c a p q hac hp hpc hpa hq hqc hqa).symm⟩

/-- **Edelman's Theorem** (`antimatroid_meetDistributiveLattice_iff`): finite `L` is
meet-distributive iff `L ≃o τ.Closeds` for some finite grounded anti-exchange closure `τ`. -/
theorem antimatroid_meetDistributiveLattice_iff {L : Type u} [CompleteLattice L] [Finite L] :
    IsMeetDistributiveLattice L ↔ ∃ (α : Type u) (_ : Fintype α) (τ : ClosureOperator (Set α)),
      IsAntiExchangeClosure τ ∧ τ ∅ = ∅ ∧ Nonempty (L ≃o τ.Closeds) := by
  constructor
  · intro hMD; let α := {p : L // SupIrred p}; let _ : Fintype α := Fintype.ofFinite α
    let J : L → Set α := fun x ↦ {p : α | p.1 ≤ x}; let ℱ : Set (Set α) := Set.range J
    have hJ_le (x y : L) : x ≤ y ↔ J x ⊆ J y := ⟨fun h _ hqx ↦ hqx.trans h, fun h ↦ by_contra
      fun hnot ↦ let ⟨p, hp, hpx, hpy⟩ := exists_supIrred_of_le_not_le hnot; hpy (@h ⟨p, hp⟩ hpx)⟩
    have hsp : Set.IsClosureSpace ℱ :=
      ⟨⟨⊤, Set.ext fun p ↦ by simp [J]⟩, fun _ _ ⟨x, hx⟩ ⟨y, hy⟩ ↦
        ⟨x ⊓ y, Set.ext fun p ↦ by rw [← hx, ← hy]; simp [J, le_inf_iff]⟩⟩
    have hup : Set.HasUpwardExtension ℱ := by
      refine ⟨⟨⊥, Set.ext fun p ↦ by
          simp only [J, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact fun hb ↦ p.2.ne_bot (le_bot_iff.mp hb)⟩, fun Y ⟨a, ha⟩ hYne ↦ ?_⟩
      subst ha
      obtain ⟨c, hac⟩ := exists_minimal_of_wellFoundedLT (fun z : L ↦ a < z)
        ⟨⊤, lt_of_le_of_ne le_top fun heq ↦ hYne (by subst heq; ext p; simp [J])⟩
      obtain ⟨p, ⟨hp, hpc, hpa⟩, hpuniq⟩ := existsUnique_supIrred_of_covBy hMD
        ⟨hac.1, fun z haz hzc ↦ hzc.not_ge (hac.2 haz hzc.le)⟩
      refine ⟨⟨p, hp⟩, hpa, c, Set.ext fun q ↦ ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, J]
      exact ⟨fun hqc ↦ by_cases (fun hqa : q.1 ≤ a ↦ Or.inr hqa)
          fun hqa ↦ Or.inl (Subtype.ext (hpuniq q.1 ⟨q.2, hqc, hqa⟩)),
        fun hq ↦ hq.elim (· ▸ hpc) fun hqa ↦ hqa.trans hac.1.le⟩
    let τ : ClosureOperator (Set α) := hsp.closureOperator
    obtain ⟨hAE, h0⟩ := (isAntiExchangeClosure_and_empty_iff_isConvexGeometry τ).mpr <|
      (ClosureOperator.isConvexGeometry_iff_hasUpwardExtension τ).mpr
        (by simpa [τ, ClosureOperator.closedSetFamily_closureOperator hsp] using hup)
    refine ⟨α, inferInstance, τ, hAE, h0, ⟨⟨⟨fun x ↦ ⟨J x, hsp.isClosed_closureOperator_iff.mpr
      ⟨x, rfl⟩⟩, fun S ↦ sInf {x : L | S.1 ⊆ J x}, fun x ↦ le_antisymm (sInf_le Set.Subset.rfl)
      (le_sInf fun y hy ↦ (hJ_le x y).mpr hy), fun S ↦ Subtype.ext <| by
        obtain ⟨x, hx⟩ := hsp.isClosed_closureOperator_iff.mp S.2
        have hinf : sInf {y : L | S.1 ⊆ J y} = x :=
          le_antisymm (sInf_le hx.symm.subset) (le_sInf fun y hy ↦ (hJ_le x y).mpr (hx ▸ hy))
        change J (sInf {y : L | S.1 ⊆ J y}) = S.1; rw [hinf, hx]⟩,
      fun {x y} ↦ (hJ_le x y).symm⟩⟩⟩
  · rintro ⟨α, _, τ, hτ, _, ⟨e⟩⟩
    exact (isMeetDistributiveLattice_iff_of_orderIso e).mpr (isMeetDistributiveLattice_closeds hτ)

/-- **Dual Antimatroid Form of Edelman's Theorem**. -/
theorem antimatroid_meetDistributiveLattice_dual_iff {L : Type u} [CompleteLattice L] [Finite L] :
    IsMeetDistributiveLattice L ↔
      ∃ (α : Type u) (_ : Fintype α) (_ : DecidableEq α) (ℱ : Set (Finset α)),
        PaperLib.Greedoid.IsAntimatroid (Finset.univ : Finset α) ℱ ∧ Nonempty (L ≃o (↥ℱ)ᵒᵈ) := by
  classical
  rw [antimatroid_meetDistributiveLattice_iff]; constructor
  · rintro ⟨α, _, τ, hAE, h0, ⟨e⟩⟩; let _ : DecidableEq α := Classical.decEq α
    exact ⟨α, inferInstance, inferInstance, (convexGeometryDualAntimatroidEquiv ⟨τ, hAE, h0⟩).1,
      (convexGeometryDualAntimatroidEquiv ⟨τ, hAE, h0⟩).2,
      ⟨e.trans (closedsOrderIsoDualAntimatroid ⟨τ, hAE, h0⟩)⟩⟩
  · rintro ⟨α, _, _, ℱ, hA, ⟨e⟩⟩; let τ := (convexGeometryDualAntimatroidEquiv.symm ⟨ℱ, hA⟩).1
    have hτ := (convexGeometryDualAntimatroidEquiv.symm ⟨ℱ, hA⟩).2
    have heq : (convexGeometryDualAntimatroidEquiv ⟨τ, hτ⟩).1 = ℱ :=
      congrArg Subtype.val (convexGeometryDualAntimatroidEquiv.apply_symm_apply ⟨ℱ, hA⟩)
    let e' : τ.Closeds ≃o (↥ℱ)ᵒᵈ := (closedsOrderIsoDualAntimatroid ⟨τ, hτ⟩).trans
      ⟨⟨fun X ↦ OrderDual.toDual ⟨(OrderDual.ofDual X).1, heq ▸ (OrderDual.ofDual X).2⟩,
        fun Y ↦ OrderDual.toDual ⟨(OrderDual.ofDual Y).1, heq.symm ▸ (OrderDual.ofDual Y).2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
    exact ⟨α, inferInstance, τ, hτ.1, hτ.2, ⟨e.trans e'.symm⟩⟩

end MeetDistributiveLattices

section CanonicalInstantiations

/-- **Instantiation 1a (Poset Down-Sets)**. -/
theorem isAntiExchangeClosure_downClosure (P : Type*) [PartialOrder P] :
    IsAntiExchangeClosure (Order.downClosure P) :=
  ((isAntiExchangeClosure_and_empty_iff_isConvexGeometry (Order.downClosure P)).mpr
    (Order.isConvexGeometry_downClosure P)).1

/-- **Instantiation 1b (Poset Down-Set Lattice)**. -/
theorem isMeetDistributiveLattice_lowerSet (P : Type*) [PartialOrder P] [Finite P] :
    IsMeetDistributiveLattice (LowerSet P) :=
  (isMeetDistributiveLattice_iff_of_orderIso (Order.downClosureClosedsOrderIsoLowerSet P)).mp
    (isMeetDistributiveLattice_closeds (isAntiExchangeClosure_downClosure P))

/-- Chordless-path characterization of `SimpleGraph.IsMonophonicConvex`. -/
theorem isMonophonicConvex_iff_isPath_isChordless {V : Type*} (G : SimpleGraph V) (S : Set V) :
    G.IsMonophonicConvex S ↔ ∀ ⦃u v : V⦄, u ∈ S → v ∈ S →
      ∀ ⦃p : G.Walk u v⦄, p.IsPath → p.IsChordless → ∀ ⦃z : V⦄, z ∈ p.support → z ∈ S := by
  rw [SimpleGraph.isMonophonicConvex_iff_forall_isInducedPath]
  exact ⟨fun h u v hu hv p hp hc z hz ↦
      h hu hv (SimpleGraph.Walk.isInducedPath_iff_isPath_and_isChordless.mpr ⟨hp, hc⟩) hz,
    fun h u v hu hv p hp z hz ↦ let c :=
      SimpleGraph.Walk.isInducedPath_iff_isPath_and_isChordless.mp hp; h hu hv c.1 c.2 hz⟩

/-- Simplicial elimination prefixes of `G : SimpleGraph V`. -/
inductive SimplicialEliminationPrefix {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    Finset V → Prop
  | empty : SimplicialEliminationPrefix G ∅
  | insert {F : Finset V} {v : V} (hvF : v ∉ F) (hF : SimplicialEliminationPrefix G F)
      (hsimp : (G.induce ((F : Set V)ᶜ)).IsSimplicial ⟨v, hvF⟩) :
      SimplicialEliminationPrefix G (insert v F)

/-- Monophonic convex hull closure operator `monophonicClosure G`. -/
noncomputable def monophonicClosure {V : Type*} (G : SimpleGraph V) : ClosureOperator (Set V) :=
  ClosureOperator.ofPred G.monophonicHull G.IsMonophonicConvex G.subset_monophonicHull
    G.isMonophonicConvex_monophonicHull (fun _ _ hS hcl ↦ G.monophonicHull_min hS hcl)

private theorem monophonicClosure_coe {V : Type*} (G : SimpleGraph V) (W : Set V) :
    monophonicClosure G W = G.monophonicHull W := by rw [monophonicClosure]; rfl

/-- Closed sets of `monophonicClosure G` are the monophonically convex subsets of `G`. -/
@[simp, grind =] theorem isClosed_monophonicClosure_iff {V : Type*} (G : SimpleGraph V)
    (S : Set V) : (monophonicClosure G).IsClosed S ↔ G.IsMonophonicConvex S := by
  rw [ClosureOperator.isClosed_iff]; change monophonicClosure G S = S ↔ G.IsMonophonicConvex S
  rw [monophonicClosure_coe, G.monophonicHull_eq_self_iff]

/-- Application formula for `monophonicClosure G`. -/
theorem monophonicClosure_apply {V : Type*} (G : SimpleGraph V) (W : Set V) :
    monophonicClosure G W = ⋂₀ {T : Set V | G.IsMonophonicConvex T ∧ W ⊆ T} := by
  rw [monophonicClosure_coe, G.monophonicHull_def, Set.convexityHull_def]; rfl

/-- `monophonicClosure G ∅ = ∅`. -/
@[simp] theorem monophonicClosure_empty {V : Type*} (G : SimpleGraph V) :
    monophonicClosure G ∅ = ∅ := by rw [monophonicClosure_coe, G.monophonicHull_empty]

/-- **Farber–Jamison Anti-Exchange Characterization**:
`IsAntiExchangeClosure (monophonicClosure G) ↔ G.IsChordal` on finite `V`. -/
theorem isAntiExchangeClosure_monophonicClosure_iff_isChordal {V : Type*} [Finite V]
    (G : SimpleGraph V) : IsAntiExchangeClosure (monophonicClosure G) ↔ G.IsChordal := by
  have hcoe (W : Set V) : monophonicClosure G W = Set.convexityHull G.monophonicConvexity W := by
    rw [monophonicClosure_coe, G.monophonicHull_def]
  rw [← G.hasAntiExchange_monophonicConvexity_iff_isChordal, Set.hasAntiExchange_iff,
    isAntiExchangeClosure_iff]
  refine ⟨fun h S hS x y hx hy hxy hx_in hy_in ↦ ?_, fun h A x y hxy hx hy hyx hxy' ↦ ?_⟩
  · have hSc := (isClosed_monophonicClosure_iff G S).mpr hS
    rw [← hcoe] at hx_in hy_in
    exact h S hxy.symm (fun m ↦ hy (hSc.closure_eq ▸ m)) (fun m ↦ hx (hSc.closure_eq ▸ m))
      hx_in hy_in
  · rw [hcoe, ← G.monophonicHull_def] at hx hy hyx hxy'
    have hm {w z} (hz : z ∈ G.monophonicHull (insert w A)) :
        z ∈ Set.convexityHull G.monophonicConvexity (insert w (G.monophonicHull A)) := by
      rw [← G.monophonicHull_def]
      exact G.monophonicHull_mono (Set.insert_subset_insert (G.subset_monophonicHull A)) hz
    exact h (G.isMonophonicConvex_monophonicHull A) hx hy hxy (hm hxy') (hm hyx)

/-- **Instantiation 2a (Simplicial Elimination Prefixes = Complements of Monophonically Convex
Sets)**. -/
theorem simplicialEliminationPrefix_iff_isMonophonicallyConvex {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} (hG : G.IsChordal) (F : Finset V) :
    SimplicialEliminationPrefix G F ↔ G.IsMonophonicConvex ((Fᶜ : Finset V) : Set V) := by
  constructor
  · intro hpref; induction hpref with
    | empty => rw [Finset.compl_empty, Finset.coe_univ]; exact G.isMonophonicConvex_univ
    | @insert F v hvF _ hsimp ih =>
      have hv_ext := ((by simpa [Finset.coe_compl] using ih :
        G.IsMonophonicConvex (F : Set V)ᶜ) |>.mem_monophonicExt_iff_isSimplicial.mpr ⟨hvF, hsimp⟩)
      have hconv := (SimpleGraph.mem_monophonicExt_iff.mp hv_ext).2
      rwa [show ((F : Set V)ᶜ \ {v}) = (((insert v F : Finset V)ᶜ : Finset V) : Set V) by
        ext z; simp] at hconv
  · intro hconv; induction hn : F.card using Nat.strong_induction_on generalizing F with
    | ind n ih =>
      by_cases hFempty : F = ∅
      · subst hFempty; exact SimplicialEliminationPrefix.empty
      · have hssub : ((Fᶜ : Finset V) : Set V) ⊂ Set.univ := ssubset_iff_subset_ne.mpr
          ⟨Set.subset_univ _, fun heq ↦ let ⟨v, hvF⟩ := Finset.nonempty_iff_ne_empty.mpr hFempty
            (Finset.mem_compl.mp (Finset.mem_coe.mp (heq ▸ Set.mem_univ v))) hvF⟩
        obtain ⟨v, hv_diff, hv_cl⟩ := upwardExtension_of_isAntiExchange
          ((isAntiExchangeClosure_monophonicClosure_iff_isChordal G).mpr hG)
          ((isClosed_monophonicClosure_iff G _).mpr hconv) (monophonicClosure G).isClosed_top hssub
        have hvF : v ∈ F := by simpa using hv_diff.2
        let F' : Finset V := F.erase v
        have hconvF' : G.IsMonophonicConvex ((F'ᶜ : Finset V) : Set V) := by
          rw [← show insert v ((Fᶜ : Finset V) : Set V) = ((F'ᶜ : Finset V) : Set V) by
            ext z; simp only [F', Set.mem_insert_iff, Finset.mem_coe, Finset.mem_compl,
              Finset.mem_erase]; tauto, ← isClosed_monophonicClosure_iff]; exact hv_cl
        have hF'_pref := ih F'.card (hn ▸ Finset.card_erase_lt_of_mem hvF) F' hconvF' rfl
        have hconvF_up : G.IsMonophonicConvex ((F' : Set V)ᶜ \ {v}) := by
          rw [show (F' : Set V)ᶜ \ {v} = ((Fᶜ : Finset V) : Set V) by
            ext z; simp only [F', Set.mem_sdiff, Set.mem_compl_iff, Finset.mem_coe,
              Finset.mem_erase, Set.mem_singleton_iff, Finset.mem_compl]
            exact ⟨fun h hzF ↦ h.1 ⟨fun hzv ↦ h.2 hzv, hzF⟩,
              fun hzF ↦ ⟨fun h ↦ hzF h.2, fun hzv ↦ hzF (hzv ▸ hvF)⟩⟩]
          exact hconv
        obtain ⟨_, hsimp⟩ := (by simpa [Finset.coe_compl] using hconvF' :
          G.IsMonophonicConvex (F' : Set V)ᶜ).mem_monophonicExt_iff_isSimplicial.mp <|
          SimpleGraph.mem_monophonicExt_iff.mpr ⟨Finset.notMem_erase v F, hconvF_up⟩
        rw [← Finset.insert_erase hvF]
        exact SimplicialEliminationPrefix.insert (Finset.notMem_erase v F) hF'_pref hsimp

/-- **Instantiation 2b (Chordal Simplicial Elimination Antimatroid)**. -/
theorem isAntimatroid_simplicialEliminationPrefix {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsChordal) :
    PaperLib.Greedoid.IsAntimatroid (Finset.univ : Finset V)
      {F : Finset V | SimplicialEliminationPrefix G F} := by
  rw [show {F : Finset V | SimplicialEliminationPrefix G F} =
      dualAntimatroidFamily (monophonicClosure G) by
    ext F; rw [Set.mem_ofPred_eq, simplicialEliminationPrefix_iff_isMonophonicallyConvex hG F,
      mem_dualAntimatroidFamily_iff, isClosed_monophonicClosure_iff]]
  exact isAntimatroid_dualAntimatroidFamily
    ((isAntiExchangeClosure_monophonicClosure_iff_isChordal G).mpr hG) (monophonicClosure_empty G)

/-- **Instantiation 2c (Chordal Monophonic Lattice Meet-Distributivity)**. -/
theorem isMeetDistributiveLattice_monophonicClosure_closeds {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsChordal) :
    IsMeetDistributiveLattice (monophonicClosure G).Closeds :=
  isMeetDistributiveLattice_closeds
    ((isAntiExchangeClosure_monophonicClosure_iff_isChordal G).mpr hG)

/-- **Instantiation 3 (Finite Convex-Hull Closure)**: restriction of `convexHull ℝ` to `S`. -/
noncomputable def finiteConvexClosure {V : Type*} [AddCommGroup V] [Module ℝ V] (S : Finset V) :
    ClosureOperator (Set ↥S) :=
  (Set.isClosureOp_convexHull_subtype (S : Set V)).isQuasiClosureOp.toClosureOperator

/-- Application formula for `finiteConvexClosure` via finite convex combinations. -/
theorem mem_finiteConvexClosure_iff {V : Type*} [AddCommGroup V] [Module ℝ V] (S : Finset V)
    (A : Set ↥S) (x : ↥S) : x ∈ finiteConvexClosure S A ↔ ∃ (t : Finset ↥S) (w : ↥S → ℝ),
      (t : Set ↥S) ⊆ A ∧ (∀ s ∈ t, 0 ≤ w s) ∧ ∑ s ∈ t, w s = 1 ∧ ∑ s ∈ t, w s • s.1 = x.1 := by
  rw [finiteConvexClosure, Set.IsQuasiClosureOp.toClosureOperator_apply, Set.mem_preimage]
  constructor
  · intro hx; rw [convexHull_eq] at hx
    rcases hx with ⟨ι, u, f, z, hf0, hf1, hzA, hcm⟩; classical
    choose g hgA hgz using fun i (hi : i ∈ u) ↦ hzA i hi
    let t : Finset ↥S := u.attach.image fun i ↦ g i.1 i.2
    let w : ↥S → ℝ := fun s ↦ ∑ i ∈ u.attach with g i.1 i.2 = s, f i.1
    have hmaps : ∀ i ∈ u.attach, g i.1 i.2 ∈ t := fun i _ ↦
      Finset.mem_image_of_mem _ (Finset.mem_attach u i)
    refine ⟨t, w, fun s hs ↦ let ⟨i, _, hi⟩ := Finset.mem_image.mp hs; hi ▸ hgA i.1 i.2,
      fun _ _ ↦ Finset.sum_nonneg fun i _ ↦ hf0 i.1 i.2, ?_, ?_⟩
    · convert (Finset.sum_fiberwise_of_maps_to hmaps fun i ↦ f i.1).trans
        ((Finset.sum_attach u f).trans hf1)
    · calc ∑ s ∈ t, w s • s.1 = ∑ s ∈ t, ∑ i ∈ u.attach with g i.1 i.2 = s, f i.1 • z i.1 :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_smul.trans <|
              Finset.sum_congr rfl fun i hi ↦ by rw [← (Finset.mem_filter.mp hi).2, hgz i.1 i.2]
        _ = x.1 := by
            convert (Finset.sum_fiberwise_of_maps_to hmaps fun i ↦ f i.1 • z i.1).trans
              ((Finset.sum_attach u fun i ↦ f i • z i).trans
                (by simpa [Finset.centerMass, hf1] using hcm))
  · rintro ⟨t, w, htA, hw0, hw1, hsum⟩
    exact (by simp [Finset.centerMass, hw1, hsum] : t.centerMass w Subtype.val = x.1) ▸
      (convex_convexHull ℝ _).centerMass_mem hw0 (hw1 ▸ zero_lt_one)
        fun s hs ↦ subset_convexHull ℝ _ ⟨s, htA hs, rfl⟩

/-- `finiteConvexClosure S ∅ = ∅`. -/
@[simp] theorem finiteConvexClosure_empty {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : Finset V) : finiteConvexClosure S ∅ = ∅ := by
  rw [finiteConvexClosure, Set.IsQuasiClosureOp.toClosureOperator_apply]
  exact (Set.isClosureOp_convexHull_subtype (S : Set V)).empty

/-- `finiteConvexClosure S` satisfies `IsAntiExchangeClosure`. -/
theorem isAntiExchangeClosure_finiteConvexClosure {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : Finset V) : IsAntiExchangeClosure (finiteConvexClosure S) := fun A x y hxy hx hy hyx hxy' ↦
  (Set.isAntimatroidal_iff.mp (Set.isAntimatroidal_convexHull_subtype (S : Set V)))
    A x y (by simpa [finiteConvexClosure] using hx) (by simpa [finiteConvexClosure] using hy)
    hxy (by simpa [finiteConvexClosure] using hyx) (by simpa [finiteConvexClosure] using hxy')

/-- Combinatorial Krein–Milman theorem for `finiteConvexClosure S`. -/
theorem finiteConvexClosure_extremePoints_kreinMilman {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : Finset V) {A : Set ↥S} (hA : (finiteConvexClosure S).IsClosed A) :
    finiteConvexClosure S (extremePoints (finiteConvexClosure S) A) = A :=
  closure_extremePoints_eq (isAntiExchangeClosure_finiteConvexClosure S) hA

/-- `(finiteConvexClosure S).Closeds` is a meet-distributive lattice. -/
theorem isMeetDistributiveLattice_finiteConvexClosure_closeds {V : Type*} [AddCommGroup V]
    [Module ℝ V] (S : Finset V) : IsMeetDistributiveLattice (finiteConvexClosure S).Closeds :=
  isMeetDistributiveLattice_closeds (isAntiExchangeClosure_finiteConvexClosure S)

/-- Specialization of `isAntiExchangeClosure_finiteConvexClosure` to `EuclideanSpace ℝ (Fin d)`. -/
theorem isAntiExchangeClosure_euclideanFiniteConvexClosure {d : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin d))) : IsAntiExchangeClosure (finiteConvexClosure S) :=
  isAntiExchangeClosure_finiteConvexClosure S

end CanonicalInstantiations

section SharpnessWitnesses

/-- Three collinear points `(0, 0)`, `(1, 0)`, `(2, 0)` in `ℝ²`. -/
noncomputable def collinearFin3R2 : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 0]
  | 1 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  | 2 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![2, 0]

/-- Injectivity of `collinearFin3R2`. -/
theorem collinearFin3R2_injective : Function.Injective collinearFin3R2 := fun i j hij ↦ by
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hij
  fin_cases i <;> fin_cases j <;> simp [collinearFin3R2] at h0 ⊢

private lemma mem_extremePoints_of_coord_sep (S : Finset (EuclideanSpace ℝ (Fin 2))) (q : ↥S)
    (hlo : (∀ s : ↥S, s ≠ q → 1 ≤ s.1 0) ∧ q.1 0 = 0 ∨
      (∀ s : ↥S, s ≠ q → s.1 0 ≤ 1) ∧ q.1 0 = 2) :
    q ∈ extremePoints (finiteConvexClosure S) Set.univ := by
  refine mem_extremePoints_iff.mpr ⟨Set.mem_univ _, (finiteConvexClosure S).isClosed_iff.mpr <|
    subset_antisymm (fun r hr ↦ ?_) ((finiteConvexClosure S).le_closure _)⟩
  change r ∈ finiteConvexClosure S (Set.univ \ {q}) at hr
  rw [mem_finiteConvexClosure_iff] at hr; rcases hr with ⟨t, w, ht, hw0, hw1, hsum⟩
  have hcoord : r.1 0 = ∑ s ∈ t, w s * s.1 0 := by
    simpa [Finset.sum_apply] using (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hsum).symm
  refine ⟨Set.mem_univ _, fun hrq ↦ ?_⟩
  rcases hlo with ⟨h1, hq0⟩ | ⟨h1, hq2⟩
  · have := (hw1.symm.trans_le (Finset.sum_le_sum fun s hs ↦ by
      nlinarith [hw0 s hs, h1 s (ht hs).2])).trans_eq hcoord.symm; linarith [hrq ▸ hq0]
  · have := hcoord.trans_le <|
      (Finset.sum_le_sum fun s hs ↦ by nlinarith [hw0 s hs, h1 s (ht hs).2]).trans_eq hw1
    linarith [hrq ▸ hq2]

/-- **Euclidean Collinear 3-Point Witness in `ℝ²`**. -/
private theorem collinearFin3R2_witness :
    let S : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.image collinearFin3R2
    let p0 : ↥S := ⟨collinearFin3R2 0, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (by simp))⟩
    let p1 : ↥S := ⟨collinearFin3R2 1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (by simp))⟩
    let p2 : ↥S := ⟨collinearFin3R2 2, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (by simp))⟩
    collinearFin3R2 1 = (1 / 2 : ℝ) • collinearFin3R2 0 + (1 / 2 : ℝ) • collinearFin3R2 2 ∧
      p1 ∈ finiteConvexClosure S ({p0, p2} : Set ↥S) ∧
      p1 ∉ extremePoints (finiteConvexClosure S) Set.univ ∧
      extremePoints (finiteConvexClosure S) Set.univ = ({p0, p2} : Set ↥S) ∧
      finiteConvexClosure S ({p0, p2} : Set ↥S) = Set.univ := by
  intro S p0 p1 p2
  have hmid : collinearFin3R2 1 = (1 / 2 : ℝ) • collinearFin3R2 0 +
      (1 / 2 : ℝ) • collinearFin3R2 2 := by ext i; fin_cases i <;> simp [collinearFin3R2]
  have hp_ne {i j : Fin 3} (h : i ≠ j) :
      (⟨collinearFin3R2 i, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (by simp))⟩ : ↥S) ≠
      ⟨collinearFin3R2 j, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (by simp))⟩ :=
    fun e ↦ h (collinearFin3R2_injective (congrArg Subtype.val e))
  have hmem (q : ↥S) : q = p0 ∨ q = p1 ∨ q = p2 := by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp q.2) with ⟨i, _, hi⟩
    fin_cases i <;> [left; (right; left); (right; right)] <;> exact Subtype.ext hi.symm
  have hp1_in : p1 ∈ finiteConvexClosure S ({p0, p2} : Set ↥S) := by
    rw [mem_finiteConvexClosure_iff]
    exact ⟨{p0, p2}, fun _ ↦ 1 / 2, by simp, fun _ _ ↦ by norm_num,
      by rw [Finset.sum_pair (hp_ne (by decide))]; norm_num,
      by rw [Finset.sum_pair (hp_ne (by decide))]; exact hmid.symm⟩
  have hfull : finiteConvexClosure S ({p0, p2} : Set ↥S) = Set.univ := Set.eq_univ_of_forall fun q ↦
    (hmem q).elim
      (fun h ↦ by subst h; exact (finiteConvexClosure S).le_closure _ (Set.mem_insert p0 _))
      (fun h ↦ h.elim (fun h ↦ by subst h; exact hp1_in) fun h ↦ by
        subst h; exact (finiteConvexClosure S).le_closure _ (Set.mem_insert_of_mem _ rfl))
  refine ⟨hmid, hp1_in,
    fun hext ↦ (((finiteConvexClosure S).closure_min (by rintro q (rfl | rfl) <;>
      exact ⟨Set.mem_univ _, (hp_ne (by decide)).symm⟩)
      (mem_extremePoints_iff.mp hext).2) hp1_in).2 rfl,
    subset_antisymm (extremePoints_subset_of_closure_eq hfull (Set.subset_univ _)) ?_, hfull⟩
  rintro q (rfl | rfl)
  · exact mem_extremePoints_of_coord_sep S p0 (Or.inl ⟨fun s hs ↦ by rcases hmem s with rfl | rfl |
      rfl <;> [exact (hs rfl).elim; simp [p1, collinearFin3R2]; simp [p2, collinearFin3R2]], rfl⟩)
  · exact mem_extremePoints_of_coord_sep S p2 (Or.inr ⟨fun s hs ↦ by rcases hmem s with rfl | rfl |
      rfl <;> [simp [p0, collinearFin3R2]; simp [p1, collinearFin3R2]; exact (hs rfl).elim], rfl⟩)

/-- Three-vertex path graph `P₃` (`0 - 1 - 2`) on `Fin 3`. -/
def pathGraph3 : SimpleGraph (Fin 3) := SimpleGraph.fromRel fun i j : Fin 3 ↦ i.val + 1 = j.val

/-- Definitional equality for `pathGraph3`. -/
theorem pathGraph3_def :
    pathGraph3 = SimpleGraph.fromRel (fun i j : Fin 3 ↦ i.val + 1 = j.val) := by rfl

/-- Adjacency characterization of `pathGraph3`. -/
@[simp] theorem pathGraph3_adj {i j : Fin 3} :
    pathGraph3.Adj i j ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  rw [pathGraph3_def, SimpleGraph.fromRel_adj]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨fun heq ↦ by omega, h⟩⟩

/-- `pathGraph3` is chordal. -/
theorem isChordal_pathGraph3 : pathGraph3.IsChordal := by
  rw [SimpleGraph.isChordal_iff]; intro _ c hc _ _
  have hcard : c.support.tail.length ≤ Fintype.card (Fin 3) := hc.support_nodup.length_le_card
  rw [List.length_tail, SimpleGraph.Walk.length_support, Fintype.card_fin] at hcard; omega

/-- `{0, 2}` is a simplicial elimination prefix in `pathGraph3`, while `{1}` is not. -/
private theorem pathGraph3_elimination_witness :
    PaperLib.Greedoid.IsAntimatroid (Finset.univ : Finset (Fin 3))
      {F | SimplicialEliminationPrefix pathGraph3 F} ∧
      SimplicialEliminationPrefix pathGraph3 ({0, 2} : Finset (Fin 3)) ∧
      ¬ SimplicialEliminationPrefix pathGraph3 ({1} : Finset (Fin 3)) := by
  refine ⟨isAntimatroid_simplicialEliminationPrefix isChordal_pathGraph3, ?_, fun h1 ↦ ?_⟩
  · have hsim (k : Fin 3) {F : Finset (Fin 3)} (hk : k ∉ F)
        (h : k = 0 ∨ k = 2) : (pathGraph3.induce (F : Set (Fin 3))ᶜ).IsSimplicial ⟨k, hk⟩ :=
      SimpleGraph.isSimplicial_iff.mpr fun ⟨a, _⟩ ha ⟨b, _⟩ hb _ ↦ by
        change pathGraph3.Adj k a at ha; change pathGraph3.Adj k b at hb
        rcases h with rfl | rfl <;> fin_cases a <;> fin_cases b <;> simp_all
    have h0 : SimplicialEliminationPrefix pathGraph3 ({0} : Finset (Fin 3)) :=
      .insert (Finset.notMem_empty 0) .empty (hsim 0 _ (Or.inl rfl))
    rw [Finset.pair_comm]; exact .insert (by decide) h0 (hsim 2 _ (Or.inr rfl))
  · rw [simplicialEliminationPrefix_iff_isMonophonicallyConvex isChordal_pathGraph3,
      isMonophonicConvex_iff_isPath_isChordless] at h1
    let p : pathGraph3.Walk 0 2 := SimpleGraph.Walk.cons (by simp : pathGraph3.Adj 0 1)
      (SimpleGraph.Walk.cons (by simp : pathGraph3.Adj 1 2) .nil)
    have hpc := SimpleGraph.Walk.isInducedPath_iff_isPath_and_isChordless.mp <|
      (SimpleGraph.Walk.isInducedPath_cons_cons_nil_iff
        (by simp : pathGraph3.Adj 0 1) (by simp : pathGraph3.Adj 1 2)).mpr ⟨by decide, by simp⟩
    exact absurd (Finset.mem_coe.mp (@h1 0 2 (Finset.mem_coe.mpr (by decide))
      (Finset.mem_coe.mpr (by decide)) p hpc.1 hpc.2 1 (by simp [p]))) (by decide)

private lemma isJoinSemidistributive_closeds_of_isAntiExchange {α : Type*} [Finite α]
    {τ : ClosureOperator (Set α)} (hτ : IsAntiExchangeClosure τ) :
    Lattice.IsJoinSemidistributive τ.Closeds where
  sup_inf_eq_of_sup_eq {A B C} hEq := le_antisymm
    (sup_le le_sup_left (inf_le_left.trans le_sup_right)) (by
      have hext (D : τ.Closeds) (hD : A ⊔ D = A ⊔ B) : extremePoints τ (A ⊔ B).1 ⊆ A.1 ∪ D.1 :=
        extremePoints_subset_of_closure_eq (by rw [← hD, ← ClosureOperator.coe_sup_closeds])
          (Set.union_subset (hD ▸ (le_sup_left : A ≤ A ⊔ D)) (hD ▸ (le_sup_right : D ≤ A ⊔ D)))
      have hsub : extremePoints τ (A ⊔ B).1 ⊆ A.1 ∪ (B ⊓ C).1 := fun x hx ↦
        (hext B rfl hx).elim Or.inl fun hB ↦
          (hext C hEq.symm hx).elim Or.inl fun hC ↦ Or.inr ⟨hB, hC⟩
      change (A ⊔ B).1 ⊆ (A ⊔ (B ⊓ C)).1; rw [ClosureOperator.coe_sup_closeds]
      exact (closure_extremePoints_eq hτ (A ⊔ B).2).symm.trans_subset (τ.monotone hsub))

/-- **Chordal vs. Non-Chordal Separation Witness**: `SimpleGraph.cycleGraph 4` is non-chordal,
its monophonic closure fails `IsAntiExchangeClosure`, and its closed-set lattice is not
meet-distributive. -/
private theorem witness_nonChordal_cycleGraph4 :
    ¬ (SimpleGraph.cycleGraph 4).IsChordal ∧
      ¬ IsAntiExchangeClosure (monophonicClosure (SimpleGraph.cycleGraph 4)) ∧
      ¬ IsMeetDistributiveLattice (monophonicClosure (SimpleGraph.cycleGraph 4)).Closeds := by
  refine ⟨SimpleGraph.not_isChordal_cycleGraph_four,
    (isAntiExchangeClosure_monophonicClosure_iff_isChordal _).not.mpr
      SimpleGraph.not_isChordal_cycleGraph_four, fun hMD ↦ ?_⟩
  rcases (antimatroid_meetDistributiveLattice_iff).mp hMD with ⟨α, _, τ, hAE, _, ⟨e⟩⟩
  have hjsd := (OrderIso.isJoinSemidistributive_iff e).mpr
    (isJoinSemidistributive_closeds_of_isAntiExchange hAE)
  let c := monophonicClosure (SimpleGraph.cycleGraph 4)
  let mkC (T : Set (Fin 4)) (hT : (SimpleGraph.cycleGraph 4).IsMonophonicConvex T) : c.Closeds :=
    ⟨T, (isClosed_monophonicClosure_iff _ _).mpr hT⟩
  let s01 := mkC {0, 1} SimpleGraph.isMonophonicConvex_cycleGraph_four_zero_one
  have hsup (k : Fin 4) (hk : (SimpleGraph.cycleGraph 4).monophonicHull {0, 1, k} = Set.univ) :
      s01 ⊔ mkC {k} ((SimpleGraph.cycleGraph 4).isMonophonicConvex_singleton k) = ⊤ :=
    Subtype.ext <| by
      rw [ClosureOperator.coe_sup_closeds, ClosureOperator.coe_top_closeds, monophonicClosure_coe,
        show (({0, 1} : Set (Fin 4)) ∪ {k}) = {0, 1, k} by ext z; fin_cases z <;> simp,
        hk, Set.top_eq_univ]
  have hsup2 := hsup 2 SimpleGraph.monophonicHull_cycleGraph_four_zero_one_two
  have hinf23 : mkC {2} ((SimpleGraph.cycleGraph 4).isMonophonicConvex_singleton 2) ⊓
      mkC {3} ((SimpleGraph.cycleGraph 4).isMonophonicConvex_singleton 3) = ⊥ := Subtype.ext <| by
    rw [ClosureOperator.coe_inf_closeds, ClosureOperator.coe_bot_closeds, Set.bot_eq_empty,
      monophonicClosure_empty]; ext z; fin_cases z <;> simp [mkC]
  have hsd := hjsd.sup_inf_eq_of_sup_eq
    (hsup2.trans (hsup 3 SimpleGraph.monophonicHull_cycleGraph_four_zero_one_three).symm)
  rw [hinf23, sup_bot_eq, hsup2] at hsd
  have h2 : (2 : Fin 4) ∈ (s01 : Set (Fin 4)) :=
    hsd.symm ▸ (Set.mem_univ 2 : (2 : Fin 4) ∈ ((⊤ : c.Closeds) : Set (Fin 4)))
  simp [s01, mkC] at h2

/-- **Non-Meet-Distributive Lattice Witnesses**: `M₃` (`5`-element modular non-distributive diamond)
and `N₅` (`5`-element non-modular pentagon) both fail `IsMeetDistributiveLattice`. -/
theorem exists_finiteLattice_not_isMeetDistributive :
    ∃ (L₁ L₂ : Type) (_ : CompleteLattice L₁) (_ : Fintype L₁)
      (_ : CompleteLattice L₂) (_ : Fintype L₂),
      Fintype.card L₁ = 5 ∧ IsModularLattice L₁ ∧
        ¬ (∀ x y z : L₁, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)) ∧
      Fintype.card L₂ = 5 ∧ ¬ IsModularLattice L₂ ∧
      ¬ IsMeetDistributiveLattice L₁ ∧ ¬ IsMeetDistributiveLattice L₂ := by
  let eM : Fin 5 ≃ ModularM (Fin 3) :=
    ⟨![ModularM.bot, ModularM.atom 0, ModularM.atom 1, ModularM.atom 2, ModularM.top],
     fun | .bot => 0 | .atom 0 => 1 | .atom 1 => 2 | .atom 2 => 3 | .top => 4,
     fun i ↦ by fin_cases i <;> rfl,
     fun x ↦ by rcases x with _ | i | _ <;> [rfl; (fin_cases i <;> rfl); rfl]⟩
  let fM : Fintype (ModularM (Fin 3)) := Fintype.ofEquiv (Fin 5) eM
  let cM : CompleteLattice (ModularM (Fin 3)) := @Fintype.toCompleteLattice _ fM _ _
  let cP : CompleteLattice PentagonN5 := @Fintype.toCompleteLattice PentagonN5 _ _ _
  refine ⟨ModularM (Fin 3), PentagonN5, cM, fM, cP, inferInstance,
    by rw [← @Fintype.card_congr _ _ _ fM eM, Fintype.card_fin],
    ModularM.instIsModularLattice,
    fun h ↦ ModularM.not_isDistribLattice_fin_three (isDistribLattice_iff_inf_sup_left.mpr h),
    PentagonN5.card, PentagonN5.not_isModularLattice, fun hMD ↦ ?_, fun hMD ↦ ?_⟩
  · rcases (antimatroid_meetDistributiveLattice_iff).mp hMD with ⟨α, _, τ, hAE, _, ⟨e⟩⟩
    exact ModularM.not_isJoinSemidistributive_fin_three
      ((OrderIso.isJoinSemidistributive_iff e).mpr
        (isJoinSemidistributive_closeds_of_isAntiExchange hAE))
  · have hcov : ∀ x : PentagonN5, x = .b ∨ x = .c → x ⋖ (⊤ : PentagonN5) :=
      fun x hx ↦ ⟨by rcases hx with rfl | rfl <;> decide, fun z hz1 hz2 ↦ by
        rcases hx with rfl | rfl <;> cases z <;> exact absurd (And.intro hz1 hz2) (by decide)⟩
    have hlci : @lowerCoverInf PentagonN5 cP ⊤ = ⊥ := by
      rw [lowerCoverInf_def]; exact le_antisymm (inf_le_right.trans <| (le_inf
        (sInf_le (hcov _ (Or.inr rfl))) (sInf_le (hcov _ (Or.inl rfl)))).trans_eq
        (PentagonN5.c_inf_b.trans PentagonN5.bot_eq)) bot_le
    have heq := ((isMeetDistributiveLattice_iff PentagonN5).mp hMD ⊤).1 .b .a .c
      ⟨hlci ▸ bot_le, le_top⟩ ⟨hlci ▸ bot_le, le_top⟩ ⟨hlci ▸ bot_le, le_top⟩
    rw [PentagonN5.a_sup_c, ← PentagonN5.top_eq, inf_top_eq, PentagonN5.b_inf_a,
      PentagonN5.b_inf_c, ← PentagonN5.bot_eq, sup_bot_eq] at heq
    exact PentagonN5.noConfusion heq

/-- Rank-1 uniform closure operator on `Fin 2`: `∅ ↦ ∅` and nonempty subsets to `Set.univ`. -/
def uniformRank1Fin2 : ClosureOperator (Set (Fin 2)) :=
  ClosureOperator.mk' (fun A ↦ {_x : Fin 2 | A.Nonempty})
    (fun _ _ hAB _ hA ↦ hA.mono hAB) (fun _ x hx ↦ ⟨x, hx⟩) (fun _ _ ⟨_, hA⟩ ↦ hA)

private lemma uniformRank1Fin2_apply (A : Set (Fin 2)) :
    uniformRank1Fin2 A = {_x : Fin 2 | A.Nonempty} := rfl

/-- **Steinitz Exchange vs. Anti-Exchange Separation Witness**. -/
private theorem witness_steinitz_vs_antiExchange :
    (IsAntiExchangeClosure (ClosureOperator.id (Set (Fin 2))) ∧
      PaperLib.OrderTheory.ClosureModular.HasExchangeProperty
        (ClosureOperator.id (Set (Fin 2)))) ∧
    (IsAntiExchangeClosure (Order.downClosure (Fin 3)) ∧ Order.downClosure (Fin 3) ∅ = ∅ ∧
      ¬ PaperLib.OrderTheory.ClosureModular.HasExchangeProperty (Order.downClosure (Fin 3))) ∧
    (PaperLib.OrderTheory.ClosureModular.HasExchangeProperty uniformRank1Fin2 ∧
      uniformRank1Fin2 ∅ = ∅ ∧ ¬ IsAntiExchangeClosure uniformRank1Fin2) := by
  refine ⟨⟨isAntiExchangeClosure_id (Fin 2),
      PaperLib.OrderTheory.ClosureModular.hasExchangeProperty_id⟩,
    ⟨isAntiExchangeClosure_downClosure (Fin 3), by ext x; simp, fun hSt ↦ ?_⟩,
    ⟨?_, by rw [uniformRank1Fin2_apply]; ext x; simp, fun hAE ↦ ?_⟩⟩
  · have h10 := (PaperLib.OrderTheory.ClosureModular.hasExchangeProperty_iff.mp hSt) ∅ (0 : Fin 3) 1
      (by simp [Order.downClosure_apply]) (by simp)
    simp [Order.downClosure_apply] at h10
  · rw [PaperLib.OrderTheory.ClosureModular.hasExchangeProperty_iff]
    intro s x y _ _; rw [uniformRank1Fin2_apply]; exact ⟨x, Set.mem_insert x s⟩
  · exact absurd (by rw [uniformRank1Fin2_apply]; exact ⟨1, Set.mem_insert 1 ∅⟩ :
        (0 : Fin 2) ∈ uniformRank1Fin2 (insert 1 ∅))
      (hAE ∅ (by decide : (0 : Fin 2) ≠ 1) (by simp [uniformRank1Fin2_apply])
        (by simp [uniformRank1Fin2_apply]) (by rw [uniformRank1Fin2_apply]; exact ⟨0, by simp⟩))

end SharpnessWitnesses
end PaperLib.Order.PataraiaAntimatroidSikorski
