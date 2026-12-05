module

public import PaperLib.RepresentationTheory.Quiver.OrientedPath
import Mathlib.Algebra.Order.Interval.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Alternating Type-A Quivers, Graded Zig-Zag Modules, and Staircase Bases

Alternating orientations `altDir N b` on type-A path quivers `OrientedPathQuiver N (altDir N b)`,
combinatorial zig-zag intervals `ZigZagInterval N`, graded `(ξ, η)`-modules with vanishing
quadratic products `IsGradedSquareZero`, Gabriel-derived zig-zag decompositions, single odd
zig-zag criteria, explicit staircase bases, and authentic `[Nontrivial]` witnesses over `ℚ`.

## Main declarations

* `TauCeti.OrientedPathQuiver.isAltSource`, `TauCeti.OrientedPathQuiver.altDir`,
  `TauCeti.OrientedPathQuiver.isAltSource_of_hom`,
  `TauCeti.OrientedPathQuiver.ZigZagInterval`,
  `TauCeti.OrientedPathQuiver.ZigZagInterval.xiHomologyDim_add_etaHomologyDim`,
  `TauCeti.OrientedPathQuiver.ZigZagInterval.xiHomologyDim_eq_one_and_etaHomologyDim_eq_one_iff`.
* `TauCeti.OrientedPathQuiver.homologyDim`,
  `TauCeti.OrientedPathQuiver.IsGradedSquareZero`,
  `TauCeti.OrientedPathQuiver.exists_zigZagInterval_decomposition`,
  `TauCeti.OrientedPathQuiver.exists_single_odd_zigZagInterval_of_homology_eq_one`,
  `TauCeti.OrientedPathQuiver.exists_staircaseBasis_of_isGradedSquareZero`.
* `TauCeti.OrientedPathQuiver.witness_alternating_A3_intervalRep_rat`,
  `TauCeti.OrientedPathQuiver.witness_A3_titsForm_root_and_nonroot`,
  `TauCeti.OrientedPathQuiver.witness_zigZagInterval_staircase_length_three`.
-/

public noncomputable section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits
open scoped BigOperators

universe u v w

namespace OrientedPathQuiver

/-! ### 1. Alternating Orientation, Zig-Zag Intervals, and Homology Combinatorics -/

section Alternating

/-- Source parity predicate on `Fin (N + 1)`: when `b = true`, even vertices are sources; when
`b = false`, odd vertices are sources. -/
@[expose] def isAltSource {N : ℕ} (b : Bool) (v : Fin (N + 1)) : Bool :=
  decide (v.val % 2 = 0) == b

/-- Alternating edge orientation on `N` edges: `altDir N b i = isAltSource b i.castSucc`. -/
@[expose] def altDir (N : ℕ) (b : Bool) : Fin N → Bool := fun i ↦ isAltSource b i.castSucc

theorem isAltSource_def {N : ℕ} (b : Bool) (v : Fin (N + 1)) :
    isAltSource b v = (decide (v.val % 2 = 0) == b) := rfl

theorem altDir_def (N : ℕ) (b : Bool) : altDir N b = fun i ↦ isAltSource b i.castSucc := rfl

@[simp, grind =] theorem isAltSource_apply {N : ℕ} (b : Bool) (v : Fin (N + 1)) :
    isAltSource b v = (decide (v.val % 2 = 0) == b) := rfl

@[simp, grind =] theorem altDir_apply (N : ℕ) (b : Bool) (i : Fin N) :
    altDir N b i = isAltSource b i.castSucc := rfl

theorem isAltSource_succ {N : ℕ} (b : Bool) (i : Fin N) :
    isAltSource b i.succ = !isAltSource b i.castSucc := by
  simp only [isAltSource_apply, Fin.val_castSucc, Fin.val_succ]
  have hmod : ((i.val + 1) % 2 = 0) ↔ ¬ (i.val % 2 = 0) := by omega
  cases b <;> by_cases h : i.val % 2 = 0 <;> simp [hmod, h]

/-- Every arrow in `OrientedPathQuiver N (altDir N b)` goes from a source to a target. -/
theorem isAltSource_of_hom {N : ℕ} {b : Bool}
    {u v : OrientedPathQuiver N (altDir N b)} (e : u ⟶ v) :
    isAltSource b u.val = true ∧ isAltSource b v.val = false := by
  cases e with
  | forward i h => rw [altDir_apply] at h; exact ⟨h, by rw [isAltSource_succ, h]; rfl⟩
  | backward i h => rw [altDir_apply] at h; exact ⟨by rw [isAltSource_succ, h]; rfl, h⟩
end Alternating

section ZigZagIntervals

/-- A combinatorial zig-zag interval `[left, right]` on `Fin (N + 1)` with alternating
orientation parameter `evenSource : Bool`. -/
@[ext]
structure ZigZagInterval (N : ℕ) : Type where
  /-- Packed ordered endpoint pair `left ≤ right` in `Fin (N + 1)`. -/
  endpoints : { p : Fin (N + 1) × Fin (N + 1) // p.1 ≤ p.2 }
  /-- Whether even-indexed vertices are sources (`true`) or targets (`false`). -/
  evenSource : Bool
  deriving DecidableEq

namespace ZigZagInterval
variable {N : ℕ}

/-- Left endpoint of a zig-zag interval. -/
@[expose] def left (I : ZigZagInterval N) : Fin (N + 1) := I.endpoints.1.1

/-- Right endpoint of a zig-zag interval. -/
@[expose] def right (I : ZigZagInterval N) : Fin (N + 1) := I.endpoints.1.2

/-- Ordering invariant `I.left ≤ I.right`. -/
theorem le (I : ZigZagInterval N) : I.left ≤ I.right := I.endpoints.2

/-- Constructor for `ZigZagInterval N` from `left ≤ right` and `evenSource`. -/
@[expose] def mk' (left right : Fin (N + 1)) (hle : left ≤ right) (evenSource : Bool) :
    ZigZagInterval N := ⟨⟨(left, right), hle⟩, evenSource⟩

@[simp, grind =] theorem mk'_left (l r : Fin (N + 1)) (h : l ≤ r) (b : Bool) :
    (mk' l r h b).left = l := rfl

@[simp, grind =] theorem mk'_right (l r : Fin (N + 1)) (h : l ≤ r) (b : Bool) :
    (mk' l r h b).right = r := rfl

@[simp, grind =] theorem mk'_evenSource (l r : Fin (N + 1)) (h : l ≤ r) (b : Bool) :
    (mk' l r h b).evenSource = b := rfl

@[ext] theorem ext' {I₁ I₂ : ZigZagInterval N}
    (hl : I₁.left = I₂.left) (hr : I₁.right = I₂.right)
    (he : I₁.evenSource = I₂.evenSource) : I₁ = I₂ := by
  cases I₁; cases I₂; simp only [left, right] at hl hr; subst he
  congr 1; exact Subtype.ext (Prod.ext hl hr)

/-- Number of vertices in the zig-zag interval `[I.left, I.right]`. -/
@[expose] def length (I : ZigZagInterval N) : ℕ := I.right.val - I.left.val + 1

theorem length_def (I : ZigZagInterval N) : I.length = I.right.val - I.left.val + 1 := rfl

theorem one_le_length (I : ZigZagInterval N) : 1 ≤ I.length := by dsimp [length]; omega

/-- Number of forward (`ξ`) edges in `I`. -/
@[expose] def xiEdgeCount (I : ZigZagInterval N) : ℕ :=
  Finset.card (Finset.univ.filter fun i : Fin N ↦
    I.left.val ≤ i.val ∧ i.val + 1 ≤ I.right.val ∧ altDir N I.evenSource i = true)

/-- Number of backward (`η`) edges in `I`. -/
@[expose] def etaEdgeCount (I : ZigZagInterval N) : ℕ :=
  Finset.card (Finset.univ.filter fun i : Fin N ↦
    I.left.val ≤ i.val ∧ i.val + 1 ≤ I.right.val ∧ altDir N I.evenSource i = false)

/-- The forward and backward edges partition the `I.length - 1` edges of `I`. -/
theorem xiEdgeCount_add_etaEdgeCount (I : ZigZagInterval N) :
    I.xiEdgeCount + I.etaEdgeCount = I.length - 1 := by
  let S₁ := Finset.univ.filter fun i : Fin N ↦
    I.left.val ≤ i.val ∧ i.val + 1 ≤ I.right.val ∧ altDir N I.evenSource i = true
  let S₂ := Finset.univ.filter fun i : Fin N ↦
    I.left.val ≤ i.val ∧ i.val + 1 ≤ I.right.val ∧ altDir N I.evenSource i = false
  change S₁.card + S₂.card = I.length - 1
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ by
    rw [h1.2.2] at h2; exact Bool.noConfusion h2.2.2
  have hunion : S₁ ∪ S₂ =
      Finset.univ.filter fun i : Fin N ↦ I.left.val ≤ i.val ∧ i.val + 1 ≤ I.right.val := by
    ext i; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases altDir N I.evenSource i <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion]
  let e : { i : Fin N // I.left.val ≤ i.val ∧ i.val + 1 ≤ I.right.val } ≃
      Fin (I.right.val - I.left.val) :=
    ⟨fun ⟨i, _⟩ ↦ ⟨i.val - I.left.val, by omega⟩,
      fun j ↦ ⟨⟨I.left.val + j.val, by have := I.right.isLt; omega⟩,
        by change I.left.val ≤ I.left.val + j.val ∧ I.left.val + j.val + 1 ≤ I.right.val; omega⟩,
      fun ⟨i, _⟩ ↦ Subtype.ext (Fin.ext (by
        change I.left.val + (i.val - I.left.val) = i.val; omega)),
      fun j ↦ Fin.ext (by change I.left.val + j.val - I.left.val = j.val; omega)⟩
  have hcard : (Finset.univ.filter fun i : Fin N ↦
      I.left.val ≤ i.val ∧ i.val + 1 ≤ I.right.val).card = I.right.val - I.left.val := by
    rw [← Fintype.card_subtype]; simpa using Fintype.card_congr e
  simpa [length] using hcard

private theorem two_mul_edgeFilter_le_length (I : ZigZagInterval N) (flag : Bool) :
    2 * (Finset.univ.filter fun i : Fin N ↦
      I.left.val ≤ i.val ∧ i.val + 1 ≤ I.right.val ∧ altDir N I.evenSource i = flag).card ≤
      I.length := by
  let S := Finset.univ.filter fun i : Fin N ↦
    I.left.val ≤ i.val ∧ i.val + 1 ≤ I.right.val ∧ altDir N I.evenSource i = flag
  change 2 * S.card ≤ I.length; let f : Fin N → Finset ℕ := fun i ↦ {i.val, i.val + 1}
  have hsub : S.biUnion f ⊆ Finset.Icc I.left.val I.right.val := fun x hx ↦ by
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx; have hi' := (Finset.mem_filter.mp hi).2
    simp only [f, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hxi ⊢
    rcases hxi with rfl | rfl <;> omega
  have hpw : Set.PairwiseDisjoint (S : Set (Fin N)) f := fun i₁ hi₁ i₂ hi₂ hne ↦ by
    have heq := (Finset.mem_filter.mp hi₁).2.2.2.trans (Finset.mem_filter.mp hi₂).2.2.2.symm
    have hmod : i₁.val % 2 = i₂.val % 2 := by
      simp only [altDir_apply, isAltSource_apply, Fin.val_castSucc] at heq
      by_cases h1 : i₁.val % 2 = 0 <;> by_cases h2 : i₂.val % 2 = 0 <;>
        (try omega) <;> cases I.evenSource <;> simp_all
    have hne_val : i₁.val ≠ i₂.val := fun h ↦ hne (Fin.ext h)
    change Disjoint (f i₁) (f i₂); rw [Finset.disjoint_left]; intro x hx₁ hx₂
    simp only [f, Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;> omega
  have hle_icc := Finset.card_le_card hsub
  rw [Finset.card_biUnion hpw, Finset.sum_congr rfl (fun i _ ↦ Finset.card_pair (by omega)),
    Finset.sum_const, smul_eq_mul, Nat.card_Icc] at hle_icc
  have : I.left.val ≤ I.right.val := I.le; dsimp [length]; omega

/-- Twice each edge count is bounded by the vertex length of `I`. -/
theorem two_mul_edgeCounts_le_length (I : ZigZagInterval N) :
    2 * I.xiEdgeCount ≤ I.length ∧ 2 * I.etaEdgeCount ≤ I.length :=
  ⟨two_mul_edgeFilter_le_length I true, two_mul_edgeFilter_le_length I false⟩

/-- Expected `ξ`-homology dimension `I.length - 2 * I.xiEdgeCount` of `I`. -/
@[expose] def xiHomologyDim (I : ZigZagInterval N) : ℕ := I.length - 2 * I.xiEdgeCount

/-- Expected `η`-homology dimension `I.length - 2 * I.etaEdgeCount` of `I`. -/
@[expose] def etaHomologyDim (I : ZigZagInterval N) : ℕ := I.length - 2 * I.etaEdgeCount

theorem xiHomologyDim_def (I : ZigZagInterval N) :
    I.xiHomologyDim = I.length - 2 * I.xiEdgeCount := rfl

theorem etaHomologyDim_def (I : ZigZagInterval N) :
    I.etaHomologyDim = I.length - 2 * I.etaEdgeCount := rfl

/-- The sum of the `ξ`- and `η`-homology dimensions of any zig-zag interval is `2`. -/
theorem xiHomologyDim_add_etaHomologyDim (I : ZigZagInterval N) :
    I.xiHomologyDim + I.etaHomologyDim = 2 := by
  have := I.xiEdgeCount_add_etaEdgeCount; have := I.two_mul_edgeCounts_le_length
  have := I.one_le_length; dsimp [xiHomologyDim, etaHomologyDim]; omega

/-- Both `ξ`- and `η`-homology dimensions equal `1` if and only if `I` has odd length. -/
theorem xiHomologyDim_eq_one_and_etaHomologyDim_eq_one_iff (I : ZigZagInterval N) :
    (I.xiHomologyDim = 1 ∧ I.etaHomologyDim = 1) ↔ I.length % 2 = 1 := by
  have h1 := I.xiHomologyDim_add_etaHomologyDim; have := I.two_mul_edgeCounts_le_length
  dsimp [xiHomologyDim, etaHomologyDim] at h1 ⊢; omega
end ZigZagInterval
end ZigZagIntervals

/-! ### 2. Graded `(ξ, η)`-Modules with Vanishing Quadratic Products -/

section GradedSquareZero

/-- Homology dimension `dim (ker f / (range f ⊓ ker f))` of a linear endomorphism `f`. -/
@[expose] def homologyDim {k : Type u} [Field k] {E : Type v} [AddCommGroup E] [Module k E]
    (f : E →ₗ[k] E) : ℕ :=
  Module.finrank k (LinearMap.ker f ⧸ (LinearMap.range f ⊓ LinearMap.ker f).comap
    (LinearMap.ker f).subtype)

theorem homologyDim_def {k : Type u} [Field k] {E : Type v} [AddCommGroup E] [Module k E]
    (f : E →ₗ[k] E) : homologyDim f = Module.finrank k
      (LinearMap.ker f ⧸ (LinearMap.range f ⊓ LinearMap.ker f).comap (LinearMap.ker f).subtype) :=
  rfl

theorem homologyDim_eq_finrank_sub_two_mul {k : Type u} [Field k] {E : Type v} [AddCommGroup E]
    [Module k E] [FiniteDimensional k E] {f : E →ₗ[k] E} (hf : f.comp f = 0) :
    homologyDim f + 2 * Module.finrank k (LinearMap.range f) = Module.finrank k E ∧
      2 * Module.finrank k (LinearMap.range f) ≤ Module.finrank k E := by
  have hle : LinearMap.range f ≤ LinearMap.ker f := by
    rintro _ ⟨x, rfl⟩; exact congrArg (fun g : E →ₗ[k] E ↦ g x) hf
  have hcomap : Module.finrank k
      ((LinearMap.range f ⊓ LinearMap.ker f).comap (LinearMap.ker f).subtype) =
      Module.finrank k (LinearMap.range f) := by
    rw [inf_of_le_left hle]; exact (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have hquot : homologyDim f + Module.finrank k
      ((LinearMap.range f ⊓ LinearMap.ker f).comap (LinearMap.ker f).subtype) =
      Module.finrank k (LinearMap.ker f) := Submodule.finrank_quotient_add_finrank _
  have := LinearMap.finrank_range_add_finrank_ker f; omega

private theorem homologyDim_congr_of_comp_eq_zero {k : Type u} [Field k] {E : Type v} {E' : Type w}
    [AddCommGroup E] [Module k E] [FiniteDimensional k E]
    [AddCommGroup E'] [Module k E'] [FiniteDimensional k E']
    (e : E ≃ₗ[k] E') {f : E →ₗ[k] E} (hf : f.comp f = 0) :
    homologyDim (e.toLinearMap ∘ₗ f ∘ₗ e.symm.toLinearMap) = homologyDim f := by
  set f' := e.toLinearMap ∘ₗ f ∘ₗ e.symm.toLinearMap
  have hf' : f'.comp f' = 0 := by
    ext y; simpa [f'] using congrArg (fun g : E →ₗ[k] E ↦ e (g (e.symm y))) hf
  have hmap : (LinearMap.range f).map e.toLinearMap = LinearMap.range f' := by
    ext y; simp only [f', Submodule.mem_map, LinearMap.mem_range, LinearMap.comp_apply,
      LinearEquiv.coe_coe]
    exact ⟨fun ⟨_, ⟨x, rfl⟩, hy⟩ ↦ ⟨e x, by simpa using hy⟩,
      fun ⟨z, hz⟩ ↦ ⟨f (e.symm z), ⟨e.symm z, rfl⟩, hz⟩⟩
  have hrk : Module.finrank k (LinearMap.range f') = Module.finrank k (LinearMap.range f) := by
    rw [← hmap]; exact (e.submoduleMap (LinearMap.range f)).finrank_eq.symm
  have h1 := (homologyDim_eq_finrank_sub_two_mul hf).1
  have h2 := (homologyDim_eq_finrank_sub_two_mul hf').1
  rw [hrk, ← e.finrank_eq] at h2; omega

/-- Predicate asserting that `(V, xi, eta)` is a `Fin (N + 1)`-graded `(ξ, η)`-module on which
`ξ` raises grading by `1`, `η` lowers grading by `1`, and all quadratic products
`ξ², η², ξη, ηξ` vanish. -/
@[expose] def IsGradedSquareZero {k : Type u} [Ring k] {E : Type v} [AddCommGroup E] [Module k E]
    {N : ℕ} (V : Fin (N + 1) → Submodule k E) (xi eta : E →ₗ[k] E) : Prop :=
  DirectSum.IsInternal V ∧
    (∀ i : Fin N, ∀ x ∈ V i.castSucc, xi x ∈ V i.succ) ∧
    (∀ x ∈ V (Fin.last N), xi x = 0) ∧
    (∀ i : Fin N, ∀ x ∈ V i.succ, eta x ∈ V i.castSucc) ∧
    (∀ x ∈ V 0, eta x = 0) ∧
    xi.comp xi = 0 ∧ eta.comp eta = 0 ∧ xi.comp eta = 0 ∧ eta.comp xi = 0

theorem isGradedSquareZero_iff {k : Type u} [Ring k] {E : Type v} [AddCommGroup E] [Module k E]
    {N : ℕ} (V : Fin (N + 1) → Submodule k E) (xi eta : E →ₗ[k] E) :
    IsGradedSquareZero V xi eta ↔
      DirectSum.IsInternal V ∧
        (∀ i : Fin N, ∀ x ∈ V i.castSucc, xi x ∈ V i.succ) ∧
        (∀ x ∈ V (Fin.last N), xi x = 0) ∧
        (∀ i : Fin N, ∀ x ∈ V i.succ, eta x ∈ V i.castSucc) ∧
        (∀ x ∈ V 0, eta x = 0) ∧
        xi.comp xi = 0 ∧ eta.comp eta = 0 ∧ xi.comp eta = 0 ∧ eta.comp xi = 0 := Iff.rfl

private theorem isGradedSquareZero_map {k : Type u} [Ring k] {E : Type v} {E' : Type w}
    [AddCommGroup E] [Module k E] [AddCommGroup E'] [Module k E']
    {N : ℕ} {V : Fin (N + 1) → Submodule k E} {xi eta : E →ₗ[k] E}
    (h : IsGradedSquareZero V xi eta) (e : E ≃ₗ[k] E') :
    IsGradedSquareZero (fun i ↦ (V i).map e.toLinearMap)
      (e.toLinearMap ∘ₗ xi ∘ₗ e.symm.toLinearMap)
      (e.toLinearMap ∘ₗ eta ∘ₗ e.symm.toLinearMap) := by
  have hint : DirectSum.IsInternal (fun i ↦ (V i).map e.toLinearMap) := by
    let φ : DirectSum (Fin (N + 1)) (fun i ↦ V i) ≃ₗ[k]
        DirectSum (Fin (N + 1)) (fun i ↦ (V i).map e.toLinearMap) :=
      DFinsupp.mapRange.linearEquiv fun i ↦ e.submoduleMap (V i)
    have hcomp : DirectSum.coeLinearMap (fun i ↦ (V i).map e.toLinearMap) ∘ₗ φ.toLinearMap =
        e.toLinearMap ∘ₗ DirectSum.coeLinearMap V := by
      apply DirectSum.linearMap_ext; intro i; ext x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, φ]
      have hφ : DFinsupp.mapRange.linearEquiv (fun i ↦ e.submoduleMap (V i))
          (DirectSum.lof k (Fin (N + 1)) (fun i ↦ V i) i x) =
          DirectSum.lof k (Fin (N + 1)) (fun i ↦ (V i).map e.toLinearMap) i
            (e.submoduleMap (V i) x) :=
        DFinsupp.mapRange_single (f := fun i ↦ (e.submoduleMap (V i)).toLinearMap)
          (hf := fun _ ↦ map_zero _)
      rw [hφ, DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.coeLinearMap_of,
        DirectSum.coeLinearMap_of]; rfl
    have hbij : Function.Bijective
        (DirectSum.coeLinearMap (fun i ↦ (V i).map e.toLinearMap) ∘ φ) := by
      rw [show (DirectSum.coeLinearMap (fun i ↦ (V i).map e.toLinearMap) ∘ φ) =
        (e ∘ DirectSum.coeLinearMap V) from funext fun x ↦ congrArg (fun g ↦ g x) hcomp]
      exact e.bijective.comp h.1
    exact (Function.Bijective.of_comp_iff _ φ.bijective).mp hbij
  refine ⟨hint, fun i _ ⟨x, hx, hxy⟩ ↦ ⟨xi x, h.2.1 i x hx, by subst hxy; simp⟩,
    fun _ ⟨x, hx, hxy⟩ ↦ by subst hxy; simp [h.2.2.1 x hx],
    fun i _ ⟨x, hx, hxy⟩ ↦ ⟨eta x, h.2.2.2.1 i x hx, by subst hxy; simp⟩,
    fun _ ⟨x, hx, hxy⟩ ↦ by subst hxy; simp [h.2.2.2.2.1 x hx], ?_, ?_, ?_, ?_⟩
  · ext x; simpa using congrArg (fun g : E →ₗ[k] E ↦ e (g (e.symm x))) h.2.2.2.2.2.1
  · ext x; simpa using congrArg (fun g : E →ₗ[k] E ↦ e (g (e.symm x))) h.2.2.2.2.2.2.1
  · ext x; simpa using congrArg (fun g : E →ₗ[k] E ↦ e (g (e.symm x))) h.2.2.2.2.2.2.2.1
  · ext x; simpa using congrArg (fun g : E →ₗ[k] E ↦ e (g (e.symm x))) h.2.2.2.2.2.2.2.2
end GradedSquareZero

/-! ### 3. Graded Zig-Zag Decomposition and Explicit Staircase Basis -/

section ZigZagDecomp
variable {k : Type u} [Field k] {E : Type u} [AddCommGroup E] [Module k E]
  {N : ℕ} {V : Fin (N + 1) → Submodule k E} {xi eta : E →ₗ[k] E}

private def gradedTheta (xi eta : E →ₗ[k] E) : Submodule k E := LinearMap.ker xi ⊓ LinearMap.ker eta

private def gradedAltSub (V : Fin (N + 1) → Submodule k E) (xi eta : E →ₗ[k] E)
    (b : Bool) (a : Fin (N + 1)) : Submodule k E :=
  let theta_a : Submodule k (V a) := (gradedTheta xi eta).comap (V a).subtype
  if isAltSource b a then (Classical.choose (Submodule.exists_isCompl theta_a)).map (V a).subtype
  else gradedTheta xi eta ⊓ V a

private theorem gradedAltSub_le (V : Fin (N + 1) → Submodule k E) (xi eta : E →ₗ[k] E)
    (b : Bool) (a : Fin (N + 1)) : gradedAltSub V xi eta b a ≤ V a := by
  dsimp only [gradedAltSub]; split_ifs <;> [rintro _ ⟨x, _, rfl⟩; exact inf_le_right]; exact x.2

private theorem gradedAltSub_disjoint_sup (V : Fin (N + 1) → Submodule k E) (xi eta : E →ₗ[k] E)
    (a : Fin (N + 1)) :
    Disjoint (gradedAltSub V xi eta true a) (gradedAltSub V xi eta false a) ∧
      gradedAltSub V xi eta true a ⊔ gradedAltSub V xi eta false a = V a := by
  let theta_a : Submodule k (V a) := (gradedTheta xi eta).comap (V a).subtype
  let psi_a : Submodule k (V a) := Classical.choose (Submodule.exists_isCompl theta_a)
  have hcomp : IsCompl theta_a psi_a := Classical.choose_spec (Submodule.exists_isCompl theta_a)
  have htheta_eq : (gradedTheta xi eta ⊓ V a) = theta_a.map (V a).subtype := by
    ext x; simp only [Submodule.mem_inf, Submodule.mem_map, Submodule.mem_comap,
      Submodule.coe_subtype, theta_a]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨x, h2⟩, h1, rfl⟩, fun ⟨⟨y, hy⟩, h1, hyx⟩ ↦ ⟨hyx ▸ h1, hyx ▸ hy⟩⟩
  have hdisj : Disjoint (psi_a.map (V a).subtype) (gradedTheta xi eta ⊓ V a) := by
    rw [htheta_eq, disjoint_iff]; ext x
    simp only [Submodule.mem_inf, Submodule.mem_map, Submodule.coe_subtype, Submodule.mem_bot]
    refine ⟨fun ⟨⟨⟨y, hy⟩, hy1, hxy⟩, ⟨z, hz1, hzx⟩⟩ ↦ ?_, fun h ↦ by
      subst h; exact ⟨⟨0, Submodule.zero_mem _, rfl⟩, ⟨0, Submodule.zero_mem _, rfl⟩⟩⟩
    have h0 : z ∈ theta_a ⊓ psi_a := ⟨hz1, (Subtype.ext (hzx.trans hxy.symm) : z = ⟨y, hy⟩) ▸ hy1⟩
    rw [hcomp.disjoint.eq_bot, Submodule.mem_bot] at h0
    exact hzx.symm.trans (congrArg Subtype.val h0)
  have hsup : psi_a.map (V a).subtype ⊔ (gradedTheta xi eta ⊓ V a) = V a := by
    rw [htheta_eq, ← Submodule.map_sup, sup_comm, hcomp.codisjoint.eq_top]; ext x; simp
  have hflip : isAltSource false a = !isAltSource true a := by
    simp only [isAltSource_apply]; cases decide (a.val % 2 = 0) <;> rfl
  change Disjoint (if isAltSource true a then _ else _) (if isAltSource false a then _ else _) ∧
    (if isAltSource true a then _ else _) ⊔ (if isAltSource false a then _ else _) = V a
  rw [hflip]; cases isAltSource true a
  · exact ⟨by simpa using hdisj.symm, by simpa [sup_comm] using hsup⟩
  · exact ⟨by simpa using hdisj, by simpa using hsup⟩

private theorem gradedAltSub_eq_target (b : Bool) (a : Fin (N + 1)) (ht : isAltSource b a = false) :
    gradedAltSub V xi eta b a = gradedTheta xi eta ⊓ V a := by
  dsimp only [gradedAltSub]; rw [ht]; rfl

private def edgeOp (xi eta : E →ₗ[k] E) {b : Bool}
    {u v : OrientedPathQuiver N (altDir N b)} : (u ⟶ v) → (E →ₗ[k] E)
  | .forward _ _ => xi
  | .backward _ _ => eta

private theorem gradedAltSub_edgeOp_mem (h : IsGradedSquareZero V xi eta) {b : Bool}
    {u v : OrientedPathQuiver N (altDir N b)} (e : u ⟶ v)
    {x : E} (hx : x ∈ gradedAltSub V xi eta b u.val) :
    edgeOp xi eta e x ∈ gradedAltSub V xi eta b v.val := by
  cases e with
  | forward i hdir =>
    rw [gradedAltSub_eq_target b i.succ (by rw [isAltSource_succ, ← altDir_apply, hdir]; rfl)]
    exact ⟨⟨congrArg (fun g : E →ₗ[k] E ↦ g x) h.2.2.2.2.2.1,
      congrArg (fun g : E →ₗ[k] E ↦ g x) h.2.2.2.2.2.2.2.2⟩,
      h.2.1 i x (gradedAltSub_le V xi eta b i.castSucc hx)⟩
  | backward i hdir =>
    rw [gradedAltSub_eq_target b i.castSucc (by rw [← altDir_apply, hdir])]
    exact ⟨⟨congrArg (fun g : E →ₗ[k] E ↦ g x) h.2.2.2.2.2.2.2.1,
      congrArg (fun g : E →ₗ[k] E ↦ g x) h.2.2.2.2.2.2.1⟩,
      h.2.2.2.1 i x (gradedAltSub_le V xi eta b i.succ hx)⟩

private def gradedAltPrefunctor (h : IsGradedSquareZero V xi eta) (b : Bool) :
    OrientedPathQuiver N (altDir N b) ⥤q ModuleCat.{u, u} k where
  obj v := ModuleCat.of k (gradedAltSub V xi eta b v.val)
  map {u v} e := ModuleCat.ofHom
    (((edgeOp xi eta e).comp (gradedAltSub V xi eta b u.val).subtype).codRestrict
      (gradedAltSub V xi eta b v.val) fun x ↦ gradedAltSub_edgeOp_mem h e x.2)

private def gradedAltRep (h : IsGradedSquareZero V xi eta) (b : Bool) :
    QuiverRep.{u, 0, 0, u} k (OrientedPathQuiver N (altDir N b)) :=
  Paths.lift (gradedAltPrefunctor h b)

private theorem gradedAltRep_isFinDim [FiniteDimensional k E]
    (h : IsGradedSquareZero V xi eta) (b : Bool) :
    IsFinDim k (OrientedPathQuiver N (altDir N b)) (gradedAltRep h b) :=
  isFinDim_iff.mpr fun _ ↦ inferInstanceAs (FiniteDimensional k (gradedAltSub V xi eta b _))

private theorem gradedAltRep_map_toPath (h : IsGradedSquareZero V xi eta) {b : Bool}
    {u v : OrientedPathQuiver N (altDir N b)} (e : u ⟶ v)
    (x : (gradedAltRep h b).obj ((Paths.of _).obj u)) :
    ((gradedAltRep h b).map e.toPath x : gradedAltSub V xi eta b v.val).1 =
      edgeOp xi eta e (x : gradedAltSub V xi eta b u.val).1 := by
  change (((Paths.lift (gradedAltPrefunctor h b)).map e.toPath x :
    gradedAltSub V xi eta b v.val).1) = _; rw [Paths.lift_toPath]; rfl

private theorem finrank_iSup_of_iSupIndep [FiniteDimensional k E]
    {ι : Type} [Fintype ι] (W : ι → Submodule k E) (hW : iSupIndep W) :
    Module.finrank k (⨆ i : ι, W i : Submodule k E) = ∑ i : ι, Module.finrank k (W i) := by
  classical
  let S : Submodule k E := ⨆ i : ι, W i
  let A : ι → Submodule k S := fun i ↦ (W i).comap S.subtype
  have hsub : DirectSum.IsInternal A :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (by
        rw [iSupIndep_def] at hW ⊢; intro i; rw [disjoint_iff]; apply le_antisymm _ bot_le
        rintro ⟨x, _⟩ ⟨h1, h2⟩
        have h2' : x ∈ ⨆ (j : ι) (_ : j ≠ i), W j :=
          (iSup₂_le fun j hj ↦ Submodule.comap_mono
            (le_iSup₂ (f := fun j (_ : j ≠ i) ↦ W j) j hj)) h2
        have hx0 : x ∈ W i ⊓ ⨆ (j : ι) (_ : j ≠ i), W j := ⟨h1, h2'⟩
        rw [disjoint_iff.mp (hW i), Submodule.mem_bot] at hx0; exact Subtype.ext hx0)
      (by
        rw [eq_top_iff]; rintro ⟨x, hx⟩ _
        have h1 : x ∈ (⨆ i : ι, A i).map S.subtype := by
          rw [Submodule.map_iSup, show (⨆ i : ι, (A i).map S.subtype) = S from
            iSup_congr fun i ↦ Submodule.map_comap_eq_self
              ((Submodule.range_subtype S).symm ▸ le_iSup W i)]; exact hx
        obtain ⟨y, hy, hyx⟩ := h1; exact (Subtype.ext hyx : y = ⟨x, hx⟩) ▸ hy)
  rw [(LinearEquiv.ofBijective (DirectSum.coeLinearMap A) hsub).finrank_eq.symm,
    (DirectSum.linearEquivFunOnFintype k ι (fun i ↦ A i)).finrank_eq, Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun i _ ↦ (Submodule.comapSubtypeEquivOfLe (le_iSup W i)).finrank_eq

private theorem finrank_E_eq_sum_gradedAltSub [FiniteDimensional k E]
    (h : IsGradedSquareZero V xi eta) :
    Module.finrank k E =
      (∑ a : Fin (N + 1), Module.finrank k (gradedAltSub V xi eta true a)) +
      (∑ a : Fin (N + 1), Module.finrank k (gradedAltSub V xi eta false a)) := by
  rw [(LinearEquiv.ofBijective (DirectSum.coeLinearMap V) h.1).finrank_eq.symm,
    (DirectSum.linearEquivFunOnFintype k (Fin (N + 1)) (fun a ↦ V a)).finrank_eq,
    Module.finrank_pi_fintype, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  obtain ⟨hdisj, hsup⟩ := gradedAltSub_disjoint_sup V xi eta a
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq
    (gradedAltSub V xi eta true a) (gradedAltSub V xi eta false a)
  rw [hsup, hdisj.eq_bot, finrank_bot, add_zero] at hadd; exact hadd

private theorem altDir_false_eq (i : Fin N) : altDir N false i = !altDir N true i := by
  simp only [altDir_apply, isAltSource_apply]; cases decide (i.castSucc.val % 2 = 0) <;> rfl

private theorem finrank_range_map_of_iso {dir : Fin N → Bool}
    {M₁ M₂ : QuiverRep.{u, 0, 0, u} k (OrientedPathQuiver N dir)} (e : M₁ ≅ M₂)
    {u' v' : OrientedPathQuiver N dir}
    (p : (Paths.of (OrientedPathQuiver N dir)).obj u' ⟶ (Paths.of _).obj v') :
    Module.finrank k (LinearMap.range (M₁.map p).hom) =
      Module.finrank k (LinearMap.range (M₂.map p).hom) := by
  let ev := (e.app ((Paths.of _).obj v')).toLinearEquiv
  let eu := (e.app ((Paths.of _).obj u')).toLinearEquiv
  have hmap : (LinearMap.range (M₁.map p).hom).map ev.toLinearMap =
      LinearMap.range (M₂.map p).hom := by
    ext y; simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe]
    refine ⟨fun ⟨_, ⟨x, rfl⟩, hy⟩ ↦
        ⟨eu x, ((ConcreteCategory.congr_hom (e.hom.naturality p) x).symm).trans hy⟩,
      fun ⟨x', hx'⟩ ↦ ⟨(M₁.map p).hom (eu.symm x'), ⟨eu.symm x', rfl⟩, ?_⟩⟩
    have h1 : ev ((M₁.map p).hom (eu.symm x')) = (M₂.map p).hom (eu (eu.symm x')) :=
      ConcreteCategory.congr_hom (e.hom.naturality p) (eu.symm x')
    simpa [hx'] using h1
  exact (ev.submoduleMap (LinearMap.range (M₁.map p).hom)).finrank_eq.trans (by rw [hmap])

private theorem finrank_range_biproduct_map {dir : Fin N → Bool} {n : ℕ}
    (P : Fin n → QuiverRep.{u, 0, 0, u} k (OrientedPathQuiver N dir))
    (hfd : ∀ r, IsFinDim k (OrientedPathQuiver N dir) (P r))
    {u' v' : OrientedPathQuiver N dir}
    (p : (Paths.of (OrientedPathQuiver N dir)).obj u' ⟶ (Paths.of _).obj v') :
    Module.finrank k (LinearMap.range ((⨁ P).map p).hom) =
      ∑ r : Fin n, Module.finrank k (LinearMap.range ((P r).map p).hom) := by
  let eW : ∀ w : OrientedPathQuiver N dir,
      ((⨁ P).obj ((Paths.of _).obj w)) ≃ₗ[k] (∀ r : Fin n, (P r).obj ((Paths.of _).obj w)) :=
    fun w ↦ (((evaluation (Paths (OrientedPathQuiver N dir)) (ModuleCat.{u, u} k)).obj
        ((Paths.of _).obj w)).mapBiproduct P).toLinearEquiv.trans
      (ModuleCat.biproductIsoPi (fun r ↦ (P r).obj ((Paths.of _).obj w))).toLinearEquiv
  let prodMap : (∀ r : Fin n, (P r).obj ((Paths.of _).obj u')) →ₗ[k]
      (∀ r : Fin n, (P r).obj ((Paths.of _).obj v')) :=
    LinearMap.pi fun r ↦ ((P r).map p).hom.comp (LinearMap.proj r)
  have hπ : ∀ (w : OrientedPathQuiver N dir) (z : (⨁ P).obj ((Paths.of _).obj w)) (r : Fin n),
      eW w z r = ((biproduct.π P r).app ((Paths.of _).obj w)).hom z := fun w z r ↦ by
    have h1 : (((evaluation _ _).obj ((Paths.of _).obj w)).mapBiproduct P).hom ≫
        biproduct.π (fun r ↦ (P r).obj ((Paths.of _).obj w)) r =
        (biproduct.π P r).app ((Paths.of _).obj w) := by
      rw [Functor.mapBiproduct_hom]; exact biproduct.lift_π _ r
    exact ConcreteCategory.congr_hom h1 z
  have hcomm : ∀ x, eW v' (((⨁ P).map p).hom x) = prodMap (eW u' x) := fun x ↦ funext fun r ↦ by
    change eW v' (((⨁ P).map p).hom x) r = ((P r).map p).hom (eW u' x r); rw [hπ v', hπ u']
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
      ConcreteCategory.congr_hom ((biproduct.π P r).naturality p) x
  have hrng : (LinearMap.range ((⨁ P).map p).hom).map (eW v').toLinearMap =
      Submodule.pi Set.univ (fun r ↦ LinearMap.range ((P r).map p).hom) := by
    ext y; simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_pi, Set.mem_univ,
      forall_true_left, LinearEquiv.coe_coe]
    refine ⟨fun ⟨_, ⟨x, rfl⟩, hy⟩ r ↦ ⟨eW u' x r, congrFun ((hcomm x).symm.trans hy) r⟩,
      fun h ↦ ?_⟩
    choose x hx using h
    exact ⟨((⨁ P).map p).hom ((eW u').symm x), ⟨(eW u').symm x, rfl⟩,
      (hcomm _).trans (funext fun r ↦ by
        change ((P r).map p).hom (eW u' ((eW u').symm x) r) = y r
        rw [LinearEquiv.apply_symm_apply]; exact hx r)⟩
  let eqPi : (Submodule.pi Set.univ (fun r ↦ LinearMap.range ((P r).map p).hom)) ≃ₗ[k]
      (∀ r : Fin n, LinearMap.range ((P r).map p).hom) :=
    { toFun := fun y r ↦ ⟨y.1 r, y.2 r trivial⟩
      invFun := fun y ↦ ⟨fun r ↦ (y r).1, fun r _ ↦ (y r).2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let : ∀ r, FiniteDimensional k ((P r).obj ((Paths.of _).obj v')) :=
    fun r ↦ (isFinDim_iff.mp (hfd r)) v'
  have heq := ((eW v').submoduleMap (LinearMap.range ((⨁ P).map p).hom)).finrank_eq
  change Module.finrank k (LinearMap.range ((⨁ P).map p).hom) =
    Module.finrank k ((LinearMap.range ((⨁ P).map p).hom).map (eW v').toLinearMap) at heq
  rw [heq, hrng, eqPi.finrank_eq, Module.finrank_pi_fintype]

private theorem finrank_biproduct_obj {dir : Fin N → Bool} {n : ℕ}
    (P : Fin n → QuiverRep.{u, 0, 0, u} k (OrientedPathQuiver N dir))
    (hfd : ∀ r, IsFinDim k (OrientedPathQuiver N dir) (P r)) (v : OrientedPathQuiver N dir) :
    Module.finrank k ((⨁ P).obj ((Paths.of _).obj v)) =
      ∑ r : Fin n, Module.finrank k ((P r).obj ((Paths.of _).obj v)) := by
  have hid : ∀ M : QuiverRep.{u, 0, 0, u} k (OrientedPathQuiver N dir),
      Module.finrank k (LinearMap.range (M.map (𝟙 ((Paths.of _).obj v))).hom) =
        Module.finrank k (M.obj ((Paths.of _).obj v)) := fun M ↦ by
    rw [M.map_id, ModuleCat.hom_id, LinearMap.range_id, finrank_top]
  simpa only [hid] using finrank_range_biproduct_map P hfd (𝟙 ((Paths.of _).obj v))

private theorem finrank_range_graded_eq [FiniteDimensional k E]
    (h : IsGradedSquareZero V xi eta) :
    Module.finrank k (LinearMap.range xi) =
      (∑ i : Fin N, if hdir : altDir N true i = true then
        Module.finrank k (LinearMap.range ((gradedAltRep h true).map
          (forwardArrow i hdir).toPath).hom) else 0) +
      (∑ i : Fin N, if hdir : altDir N false i = true then
        Module.finrank k (LinearMap.range ((gradedAltRep h false).map
          (forwardArrow i hdir).toPath).hom) else 0) ∧
    Module.finrank k (LinearMap.range eta) =
      (∑ i : Fin N, if hdir : altDir N true i = false then
        Module.finrank k (LinearMap.range ((gradedAltRep h true).map
          (backwardArrow i hdir).toPath).hom) else 0) +
      (∑ i : Fin N, if hdir : altDir N false i = false then
        Module.finrank k (LinearMap.range ((gradedAltRep h false).map
          (backwardArrow i hdir).toPath).hom) else 0) := by
  have hind : iSupIndep V := h.1.submodule_iSupIndep
  have htop : ⨆ a : Fin (N + 1), V a = ⊤ := h.1.submodule_iSup_eq_top
  have hbot_map : ∀ (f : E →ₗ[k] E) (b : Bool) (a : Fin (N + 1)) (ht : isAltSource b a = false),
      (∀ x ∈ gradedTheta xi eta, f x = 0) → (gradedAltSub V xi eta b a).map f = ⊥ :=
    fun f b a ht hf ↦ by
      rw [gradedAltSub_eq_target b a ht, Submodule.eq_bot_iff]
      rintro _ ⟨x, ⟨hx, _⟩, rfl⟩; exact hf x hx
  have hrk_arrow : ∀ (b : Bool) (u v : OrientedPathQuiver N (altDir N b)) (e : u ⟶ v),
      Module.finrank k ((gradedAltSub V xi eta b u.val).map (edgeOp xi eta e)) =
        Module.finrank k (LinearMap.range ((gradedAltRep h b).map e.toPath).hom) :=
    fun b u v e ↦ by
      let g : gradedAltSub V xi eta b u.val →ₗ[k] gradedAltSub V xi eta b v.val :=
        ((gradedAltRep h b).map e.toPath).hom
      have hmeq : (LinearMap.range g).map (gradedAltSub V xi eta b v.val).subtype =
          (gradedAltSub V xi eta b u.val).map (edgeOp xi eta e) := by
        ext y; simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.coe_subtype]
        exact ⟨fun ⟨_, ⟨x, rfl⟩, hy⟩ ↦ ⟨x.1, x.2, hy ▸ (gradedAltRep_map_toPath h e x).symm⟩,
          fun ⟨x, hx, hxy⟩ ↦ ⟨g ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩,
            (gradedAltRep_map_toPath h e ⟨x, hx⟩).trans hxy⟩⟩
      rw [← hmeq]
      exact (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).finrank_eq.symm
  constructor
  · have hrange : LinearMap.range xi = ⨆ i : Fin N, (V i.castSucc).map xi := by
      rw [← Submodule.map_top, ← htop, Submodule.map_iSup]
      refine le_antisymm (iSup_le fun a ↦ Fin.lastCases ?_
          (fun i ↦ le_iSup (fun j : Fin N ↦ (V j.castSucc).map xi) i) a)
        (iSup_le fun i ↦ le_iSup (fun j : Fin (N + 1) ↦ (V j).map xi) i.castSucc)
      rintro _ ⟨x, hx, rfl⟩; rw [h.2.2.1 x hx]; exact Submodule.zero_mem _
    have hindW : iSupIndep (fun i : Fin N ↦ (V i.castSucc).map xi) :=
      (hind.comp (Fin.succ_injective N)).mono fun i _ ⟨x, hx, hxy⟩ ↦ hxy ▸ h.2.1 i x hx
    rw [hrange, finrank_iSup_of_iSupIndep _ hindW, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← (gradedAltSub_disjoint_sup V xi eta i.castSucc).2, Submodule.map_sup]
    by_cases hdir : altDir N true i = true
    · have hf : altDir N false i = false := by rw [altDir_false_eq, hdir]; rfl
      rw [hbot_map xi false i.castSucc hf (fun _ hx ↦ hx.1), sup_bot_eq,
        dite_eq_left hdir, dite_eq_right (by rw [hf]; decide), add_zero]
      exact hrk_arrow true _ _ (forwardArrow i hdir)
    · have ht : altDir N true i = false := Bool.eq_false_iff.mpr hdir
      have hf : altDir N false i = true := by rw [altDir_false_eq, ht]; rfl
      rw [hbot_map xi true i.castSucc ht (fun _ hx ↦ hx.1), bot_sup_eq,
        dite_eq_right hdir, dite_eq_left hf, zero_add]
      exact hrk_arrow false _ _ (forwardArrow i hf)
  · have hrange : LinearMap.range eta = ⨆ i : Fin N, (V i.succ).map eta := by
      rw [← Submodule.map_top, ← htop, Submodule.map_iSup]
      refine le_antisymm (iSup_le fun a ↦ Fin.cases ?_
          (fun i ↦ le_iSup (fun j : Fin N ↦ (V j.succ).map eta) i) a)
        (iSup_le fun i ↦ le_iSup (fun j : Fin (N + 1) ↦ (V j).map eta) i.succ)
      rintro _ ⟨x, hx, rfl⟩; rw [h.2.2.2.2.1 x hx]; exact Submodule.zero_mem _
    have hindW : iSupIndep (fun i : Fin N ↦ (V i.succ).map eta) :=
      (hind.comp (Fin.castSucc_injective N)).mono fun i _ ⟨x, hx, hxy⟩ ↦ hxy ▸ h.2.2.2.1 i x hx
    rw [hrange, finrank_iSup_of_iSupIndep _ hindW, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← (gradedAltSub_disjoint_sup V xi eta i.succ).2, Submodule.map_sup]
    by_cases hdir : altDir N true i = false
    · have hf : altDir N false i = true := by rw [altDir_false_eq, hdir]; rfl
      rw [hbot_map eta false i.succ (by rw [isAltSource_succ, ← altDir_apply, hf]; rfl)
        (fun _ hx ↦ hx.2), sup_bot_eq, dite_eq_left hdir, dite_eq_right (by rw [hf]; decide),
        add_zero]
      exact hrk_arrow true _ _ (backwardArrow i hdir)
    · have ht : altDir N true i = true := Bool.eq_true_of_not_eq_false hdir
      have hf : altDir N false i = false := by rw [altDir_false_eq, ht]; rfl
      rw [hbot_map eta true i.succ (by rw [isAltSource_succ, ← altDir_apply, ht]; rfl)
        (fun _ hx ↦ hx.2), bot_sup_eq, dite_eq_right hdir, dite_eq_left hf, zero_add]
      exact hrk_arrow false _ _ (backwardArrow i hf)

private theorem sum_intervalRep_stats (b : Bool)
    (a c : OrientedPathQuiver N (altDir N b)) (hac : a ≤ c) :
    let I := ZigZagInterval.mk' a.val c.val hac b
    (∑ v : Fin (N + 1), Module.finrank k
      ((intervalRep k (altDir N b) a c).obj ((Paths.of _).obj ⟨v⟩))) = I.length ∧
    (∑ i : Fin N, if hdir : altDir N b i = true then
      Module.finrank k (LinearMap.range ((intervalRep k (altDir N b) a c).map
        (forwardArrow i hdir).toPath).hom) else 0) = I.xiEdgeCount ∧
    (∑ i : Fin N, if hdir : altDir N b i = false then
      Module.finrank k (LinearMap.range ((intervalRep k (altDir N b) a c).map
        (backwardArrow i hdir).toPath).hom) else 0) = I.etaEdgeCount := by
  intro I; have hac' : a.val.val ≤ c.val.val := hac
  have hrk_arrow : ∀ (u' v' : OrientedPathQuiver N (altDir N b)) (e : u' ⟶ v'),
      Module.finrank k (LinearMap.range ((intervalRep k (altDir N b) a c).map e.toPath).hom) =
        if (a ≤ u' ∧ u' ≤ c) ∧ (a ≤ v' ∧ v' ≤ c) then 1 else 0 := fun u' v' e ↦ by
    have hact : ∀ x : (intervalRep k (altDir N b) a c).obj ((Paths.of _).obj u'),
        ((intervalRep k (altDir N b) a c).map e.toPath).hom x =
          intervalRepCoord k (altDir N b) a c u' x •
            (if (a ≤ u' ∧ u' ≤ c) ∧ (a ≤ v' ∧ v' ≤ c) then
              intervalRepGenerator k (altDir N b) a c v' else 0) := fun x ↦ by
      have hx0 := intervalRepCoord_smul_intervalRepGenerator k (altDir N b) a c u' x
      exact (congrArg (((intervalRep k (altDir N b) a c).map e.toPath).hom) hx0.symm).trans
        ((((intervalRep k (altDir N b) a c).map e.toPath).hom.map_smul _ _).trans
          (congrArg _ (intervalRep_map_toPath_generator k (altDir N b) a c e)))
    split_ifs with h
    · refine (finrank_eq_one_iff_of_ne_zero'
        ⟨intervalRepGenerator k (altDir N b) a c v',
          ⟨intervalRepGenerator k (altDir N b) a c u', by
            rw [intervalRep_map_toPath_generator, ite_eq_left h]⟩⟩
        (fun hz ↦ intervalRepGenerator_ne_zero k (altDir N b) a c h.2
          (congrArg Subtype.val hz))).mpr fun ⟨y, x, hx⟩ ↦
        ⟨intervalRepCoord k (altDir N b) a c u' x, Subtype.ext ?_⟩
      have hx' := hact x; rw [ite_eq_left h] at hx'; exact hx'.symm.trans hx
    · rw [show LinearMap.range ((intervalRep k (altDir N b) a c).map e.toPath).hom = ⊥ by
        rw [Submodule.eq_bot_iff]; rintro _ ⟨x, rfl⟩
        have hx' := hact x; rw [ite_eq_right h, smul_zero] at hx'; exact hx', finrank_bot]
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [finrank_intervalRep_obj]
    let e : { v : Fin (N + 1) // a.val.val ≤ v.val ∧ v.val ≤ c.val.val } ≃
        Fin (c.val.val - a.val.val + 1) :=
      ⟨fun ⟨v, _⟩ ↦ ⟨v.val - a.val.val, by omega⟩,
        fun j ↦ ⟨⟨a.val.val + j.val, by have := c.val.isLt; omega⟩, by
          have := j.isLt
          change a.val.val ≤ a.val.val + j.val ∧ a.val.val + j.val ≤ c.val.val; omega⟩,
        fun ⟨v, _⟩ ↦ Subtype.ext (Fin.ext (by
          change a.val.val + (v.val - a.val.val) = v.val; omega)),
        fun j ↦ Fin.ext (by change a.val.val + j.val - a.val.val = j.val; omega)⟩
    have hcard : (Finset.univ.filter fun v : Fin (N + 1) ↦
        a ≤ (⟨v⟩ : OrientedPathQuiver N (altDir N b)) ∧
        (⟨v⟩ : OrientedPathQuiver N (altDir N b)) ≤ c).card = c.val.val - a.val.val + 1 := by
      rw [← Fintype.card_subtype]; simpa using Fintype.card_congr e
    simpa [Finset.sum_boole, ZigZagInterval.length, I] using hcard
  · have hterm : ∀ i : Fin N,
        (if hdir : altDir N b i = true then
          Module.finrank k (LinearMap.range ((intervalRep k (altDir N b) a c).map
            (forwardArrow i hdir).toPath).hom) else 0) =
        if a.val.val ≤ i.val ∧ i.val + 1 ≤ c.val.val ∧ altDir N b i = true then 1 else 0 :=
      fun i ↦ by
        by_cases hdir : altDir N b i = true
        · rw [dite_eq_left hdir, hrk_arrow]
          exact if_congr (show ((a.val.val ≤ i.val ∧ i.val ≤ c.val.val) ∧
            (a.val.val ≤ i.val + 1 ∧ i.val + 1 ≤ c.val.val)) ↔ _ from
            ⟨fun h ↦ ⟨h.1.1, h.2.2, hdir⟩, fun h ↦ ⟨⟨h.1, by omega⟩, ⟨by omega, h.2.1⟩⟩⟩) rfl rfl
        · rw [dite_eq_right hdir, ite_eq_right (fun h ↦ hdir h.2.2)]
    simp_rw [hterm, Finset.sum_boole]; rfl
  · have hterm : ∀ i : Fin N,
        (if hdir : altDir N b i = false then
          Module.finrank k (LinearMap.range ((intervalRep k (altDir N b) a c).map
            (backwardArrow i hdir).toPath).hom) else 0) =
        if a.val.val ≤ i.val ∧ i.val + 1 ≤ c.val.val ∧ altDir N b i = false then 1 else 0 :=
      fun i ↦ by
        by_cases hdir : altDir N b i = false
        · rw [dite_eq_left hdir, hrk_arrow]
          exact if_congr (show ((a.val.val ≤ i.val + 1 ∧ i.val + 1 ≤ c.val.val) ∧
            (a.val.val ≤ i.val ∧ i.val ≤ c.val.val)) ↔ _ from
            ⟨fun h ↦ ⟨h.2.1, h.1.2, hdir⟩, fun h ↦ ⟨⟨by omega, h.2.1⟩, ⟨h.1, by omega⟩⟩⟩) rfl rfl
        · rw [dite_eq_right hdir, ite_eq_right (fun h ↦ hdir h.2.2)]
    simp_rw [hterm, Finset.sum_boole]; rfl

private theorem gradedAltRep_iso_stats
    (h : IsGradedSquareZero V xi eta) (b : Bool) {n : ℕ}
    {a c : Fin n → OrientedPathQuiver N (altDir N b)} (hac : ∀ r, a r ≤ c r)
    (e : gradedAltRep h b ≅ ⨁ fun r ↦ intervalRep k (altDir N b) (a r) (c r)) :
    let I : Fin n → ZigZagInterval N := fun r ↦ ZigZagInterval.mk' (a r).val (c r).val (hac r) b
    (∑ v : Fin (N + 1), Module.finrank k (gradedAltSub V xi eta b v)) = ∑ r, (I r).length ∧
    (∑ i : Fin N, if hdir : altDir N b i = true then
      Module.finrank k (LinearMap.range ((gradedAltRep h b).map
        (forwardArrow i hdir).toPath).hom) else 0) = ∑ r, (I r).xiEdgeCount ∧
    (∑ i : Fin N, if hdir : altDir N b i = false then
      Module.finrank k (LinearMap.range ((gradedAltRep h b).map
        (backwardArrow i hdir).toPath).hom) else 0) = ∑ r, (I r).etaEdgeCount := by
  intro I
  have hPfin : ∀ r, IsFinDim k (OrientedPathQuiver N (altDir N b))
      (intervalRep k (altDir N b) (a r) (c r)) := fun r ↦ isFinDim_intervalRep k _ (a r) (c r)
  refine ⟨?_, ?_, ?_⟩
  · have hdim : ∀ v : Fin (N + 1), Module.finrank k (gradedAltSub V xi eta b v) =
        ∑ r : Fin n, Module.finrank k
          ((intervalRep k (altDir N b) (a r) (c r)).obj ((Paths.of _).obj ⟨v⟩)) := fun v ↦ by
      have hv := congrFun (dimVector_eq_of_iso e) ⟨v⟩
      rwa [dimVector_apply, dimVector_apply, finrank_biproduct_obj _ hPfin] at hv
    simp_rw [hdim]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ (sum_intervalRep_stats b (a r) (c r) (hac r)).1
  · have hterm : ∀ i : Fin N,
        (if hdir : altDir N b i = true then
          Module.finrank k (LinearMap.range ((gradedAltRep h b).map
            (forwardArrow i hdir).toPath).hom) else 0) =
        ∑ r : Fin n, if hdir : altDir N b i = true then
          Module.finrank k (LinearMap.range ((intervalRep k (altDir N b) (a r) (c r)).map
            (forwardArrow i hdir).toPath).hom) else 0 := fun i ↦ by
      by_cases hdir : altDir N b i = true
      · simp_rw [dite_eq_left hdir]
        exact (finrank_range_map_of_iso e (forwardArrow i hdir).toPath).trans
          (finrank_range_biproduct_map _ hPfin (forwardArrow i hdir).toPath)
      · simp_rw [dite_eq_right hdir]; simp
    simp_rw [hterm]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ (sum_intervalRep_stats b (a r) (c r) (hac r)).2.1
  · have hterm : ∀ i : Fin N,
        (if hdir : altDir N b i = false then
          Module.finrank k (LinearMap.range ((gradedAltRep h b).map
            (backwardArrow i hdir).toPath).hom) else 0) =
        ∑ r : Fin n, if hdir : altDir N b i = false then
          Module.finrank k (LinearMap.range ((intervalRep k (altDir N b) (a r) (c r)).map
            (backwardArrow i hdir).toPath).hom) else 0 := fun i ↦ by
      by_cases hdir : altDir N b i = false
      · simp_rw [dite_eq_left hdir]
        exact (finrank_range_map_of_iso e (backwardArrow i hdir).toPath).trans
          (finrank_range_biproduct_map _ hPfin (backwardArrow i hdir).toPath)
      · simp_rw [dite_eq_right hdir]; simp
    simp_rw [hterm]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ (sum_intervalRep_stats b (a r) (c r) (hac r)).2.2

private theorem sum_homologyDim_add_two_mul {n : ℕ} (J : Fin n → ZigZagInterval N) :
    (∑ r, (J r).xiHomologyDim) + 2 * (∑ r, (J r).xiEdgeCount) = ∑ r, (J r).length ∧
    (∑ r, (J r).etaHomologyDim) + 2 * (∑ r, (J r).etaEdgeCount) = ∑ r, (J r).length :=
  ⟨by rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      have := (J r).two_mul_edgeCounts_le_length.1; dsimp [ZigZagInterval.xiHomologyDim]; omega,
   by rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      have := (J r).two_mul_edgeCounts_le_length.2; dsimp [ZigZagInterval.etaHomologyDim]; omega⟩

private theorem build_staircaseBasis_of_single_interval [FiniteDimensional k E]
    (h : IsGradedSquareZero V xi eta) (b : Bool)
    (a c : OrientedPathQuiver N (altDir N b)) (hac : a ≤ c)
    (e : gradedAltRep h b ≅ intervalRep k (altDir N b) a c)
    (hother : ∀ v : Fin (N + 1), gradedAltSub V xi eta (!b) v = ⊥) :
    let m := c.val.val - a.val.val + 1
    ∃ (leftForm : Bool) (topIdx : Fin (N + 1)) (_ : m - 1 ≤ topIdx.val)
      (B : Module.Basis (Fin m) k E),
      Module.finrank k E = m ∧
      (∀ j : Fin m, B j ∈ V ⟨topIdx.val - j.val, by omega⟩) ∧
      (∀ j : Fin m,
        if (j.val % 2 = 1) = leftForm then
          xi (B j) = (if hj : 0 < j.val then B ⟨j.val - 1, by omega⟩ else 0) ∧
          eta (B j) = (if hj : j.val + 1 < m then B ⟨j.val + 1, by omega⟩ else 0)
        else
          xi (B j) = 0 ∧ eta (B j) = 0) := by
  intro m; have hac' : a.val.val ≤ c.val.val := hac
  have hsub_eq : ∀ v : Fin (N + 1), gradedAltSub V xi eta b v = V v := fun v ↦ by
    obtain ⟨_, hsup⟩ := gradedAltSub_disjoint_sup V xi eta v
    cases b <;> [rw [Bool.not_false] at hother; rw [Bool.not_true] at hother] <;>
      [rw [hother v, bot_sup_eq] at hsup; rw [hother v, sup_bot_eq] at hsup] <;> exact hsup
  have hdimE : Module.finrank k E = m := by
    rw [finrank_E_eq_sum_gradedAltSub h]
    have h0 : ∑ v : Fin (N + 1), Module.finrank k (gradedAltSub V xi eta (!b) v) = 0 :=
      Finset.sum_eq_zero fun v _ ↦ by rw [hother v, finrank_bot]
    have h1 : ∑ v : Fin (N + 1), Module.finrank k (gradedAltSub V xi eta b v) = m := by
      have hdim : ∀ v : Fin (N + 1), Module.finrank k (gradedAltSub V xi eta b v) =
          Module.finrank k ((intervalRep k (altDir N b) a c).obj ((Paths.of _).obj ⟨v⟩)) :=
        fun v ↦ by
          have hv := congrFun (dimVector_eq_of_iso e) ⟨v⟩
          rwa [dimVector_apply, dimVector_apply] at hv
      simp_rw [hdim]; exact (sum_intervalRep_stats b a c hac).1
    cases b <;> [rw [Bool.not_false] at h0; rw [Bool.not_true] at h0] <;> omega
  let idx : Fin m → Fin (N + 1) := fun j ↦ ⟨c.val.val - j.val, by have := c.val.isLt; omega⟩
  have hidx_inj : Function.Injective idx := fun j₁ j₂ h12 ↦ by
    have : c.val.val - j₁.val = c.val.val - j₂.val := congrArg Fin.val h12
    have := j₁.isLt; have := j₂.isLt; exact Fin.ext (by omega)
  have hidx_mem : ∀ j : Fin m, a ≤ ⟨idx j⟩ ∧
      (⟨idx j⟩ : OrientedPathQuiver N (altDir N b)) ≤ c := fun j ↦ by
    have := j.isLt; change a.val.val ≤ c.val.val - j.val ∧ c.val.val - j.val ≤ c.val.val; omega
  let gen : ∀ v : Fin (N + 1), (gradedAltRep h b).obj ((Paths.of _).obj ⟨v⟩) := fun v ↦
    (e.inv.app ((Paths.of _).obj ⟨v⟩)).hom (intervalRepGenerator k (altDir N b) a c ⟨v⟩)
  let genVal : Fin (N + 1) → E := fun v ↦ (gen v : gradedAltSub V xi eta b v).1
  have hb_mem : ∀ j : Fin m, genVal (idx j) ∈ V (idx j) :=
    fun j ↦ hsub_eq (idx j) ▸ (gen (idx j) : gradedAltSub V xi eta b (idx j)).2
  have hb_ne : ∀ j : Fin m, genVal (idx j) ≠ 0 := fun j hz ↦ by
    have h0 : gen (idx j) = 0 := Subtype.ext hz
    have hcomp := ConcreteCategory.congr_hom (e.inv_hom_id_app ((Paths.of _).obj ⟨idx j⟩))
      (intervalRepGenerator k (altDir N b) a c ⟨idx j⟩)
    change (e.hom.app ((Paths.of _).obj ⟨idx j⟩)).hom (gen (idx j)) =
      intervalRepGenerator k (altDir N b) a c ⟨idx j⟩ at hcomp
    rw [h0, map_zero] at hcomp
    exact intervalRepGenerator_ne_zero k (altDir N b) a c (hidx_mem j) hcomp.symm
  have hli : LinearIndependent k (fun j ↦ genVal (idx j)) :=
    (h.1.submodule_iSupIndep.comp hidx_inj).linearIndependent (fun j ↦ V (idx j)) hb_mem hb_ne
  let B : Module.Basis (Fin m) k E :=
    basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hdimE])
  have hB : ∀ j : Fin m, B j = genVal (idx j) := fun j ↦
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli _) j
  have hgen_arrow : ∀ {u v : OrientedPathQuiver N (altDir N b)} (arr : u ⟶ v),
      edgeOp xi eta arr (genVal u.val) =
        if (a ≤ u ∧ u ≤ c) ∧ (a ≤ v ∧ v ≤ c) then genVal v.val else 0 := fun {u v} arr ↦ by
    have hnat := ConcreteCategory.congr_hom (e.inv.naturality arr.toPath)
      (intervalRepGenerator k (altDir N b) a c u)
    have hval : (((gradedAltRep h b).map arr.toPath).hom (gen u.val) :
        gradedAltSub V xi eta b v.val).1 =
        ((e.inv.app ((Paths.of _).obj v)).hom
          (((intervalRep k (altDir N b) a c).map arr.toPath).hom
            (intervalRepGenerator k (altDir N b) a c u)) :
          gradedAltSub V xi eta b v.val).1 := congrArg Subtype.val hnat.symm
    rw [gradedAltRep_map_toPath, intervalRep_map_toPath_generator] at hval
    split_ifs at hval ⊢ <;> [exact hval; (rw [map_zero] at hval; exact hval)]
  have hdir_of_succ : ∀ i : Fin N, isAltSource b i.succ = true → altDir N b i = false :=
    fun i hs ↦ by
      have h1 := isAltSource_succ b i; rw [hs] at h1; rw [altDir_apply]
      cases hcs : isAltSource b i.castSucc <;> [rfl; (rw [hcs] at h1; cases h1)]
  let leftForm : Bool := !isAltSource b c.val
  have hparity : ∀ j : Fin m, isAltSource b (idx j) = decide ((j.val % 2 = 1) = leftForm) :=
    fun j ↦ by
      have := j.isLt; simp only [leftForm, isAltSource_apply, idx]
      have hmod : ((c.val.val - j.val) % 2 = 0) ↔
          ((c.val.val % 2 = 0) ↔ (j.val % 2 = 0)) := by omega
      have hj1 : (j.val % 2 = 1) ↔ ¬ (j.val % 2 = 0) := by omega
      cases b <;> by_cases hc : c.val.val % 2 = 0 <;> by_cases hj2 : j.val % 2 = 0 <;>
        simp [hmod, hj1, hc, hj2]
  refine ⟨leftForm, c.val, by omega, B, hdimE, fun j ↦ hB j ▸ hb_mem j, fun j ↦ ?_⟩
  by_cases hsrc : (j.val % 2 = 1) = leftForm
  · rw [ite_eq_left hsrc]
    have hsrc' : isAltSource b (idx j) = true := by rw [hparity j, decide_eq_true hsrc]
    constructor
    · by_cases hj : 0 < j.val
      · rw [dite_eq_left hj, hB j, hB ⟨j.val - 1, by omega⟩]
        let i : Fin N := ⟨c.val.val - j.val, by have := c.val.isLt; omega⟩
        have hcast : i.castSucc = idx j := Fin.ext rfl
        have hsucc : i.succ = idx ⟨j.val - 1, by omega⟩ :=
          Fin.ext (by change c.val.val - j.val + 1 = c.val.val - (j.val - 1); omega)
        have h1 := hgen_arrow (forwardArrow i (by rw [altDir_apply, hcast, hsrc']))
        rw [ite_eq_left ⟨hcast ▸ hidx_mem j, hsucc ▸ hidx_mem ⟨j.val - 1, by omega⟩⟩] at h1
        change xi (genVal i.castSucc) = genVal i.succ at h1; rwa [hcast, hsucc] at h1
      · rw [dite_eq_right hj, hB j]
        have hidx0 : idx j = c.val := Fin.ext (by change c.val.val - j.val = c.val.val; omega)
        by_cases hcN : c.val.val = N
        · exact h.2.2.1 _ ((Fin.ext hcN : c.val = Fin.last N) ▸ hidx0 ▸ hb_mem j)
        · let i : Fin N := ⟨c.val.val, by have := c.val.isLt; omega⟩
          have hcast : i.castSucc = idx j := Fin.ext (by simp [i, hidx0])
          have h1 := hgen_arrow (forwardArrow i (by rw [altDir_apply, hcast, hsrc']))
          have hnot : ¬ ((a ≤ ⟨i.castSucc⟩ ∧
              (⟨i.castSucc⟩ : OrientedPathQuiver N (altDir N b)) ≤ c) ∧
              (a ≤ ⟨i.succ⟩ ∧ (⟨i.succ⟩ : OrientedPathQuiver N (altDir N b)) ≤ c)) := fun hm ↦ by
            have : i.val + 1 ≤ c.val.val := hm.2.2; change c.val.val + 1 ≤ _ at this; omega
          rw [ite_eq_right hnot] at h1; change xi (genVal i.castSucc) = 0 at h1; rwa [hcast] at h1
    · by_cases hj : j.val + 1 < m
      · rw [dite_eq_left hj, hB j, hB ⟨j.val + 1, hj⟩]
        let i : Fin N := ⟨c.val.val - (j.val + 1), by have := c.val.isLt; omega⟩
        have hsucc : i.succ = idx j :=
          Fin.ext (by change c.val.val - (j.val + 1) + 1 = c.val.val - j.val; omega)
        have hcast : i.castSucc = idx ⟨j.val + 1, hj⟩ := Fin.ext rfl
        have h1 := hgen_arrow (backwardArrow i (hdir_of_succ i (hsucc ▸ hsrc')))
        rw [ite_eq_left ⟨hsucc ▸ hidx_mem j, hcast ▸ hidx_mem ⟨j.val + 1, hj⟩⟩] at h1
        change eta (genVal i.succ) = genVal i.castSucc at h1; rwa [hsucc, hcast] at h1
      · rw [dite_eq_right hj, hB j]
        have hidxa : idx j = a.val :=
          Fin.ext (by have := j.isLt; change c.val.val - j.val = a.val.val; omega)
        by_cases ha0 : a.val.val = 0
        · exact h.2.2.2.2.1 _ ((Fin.ext ha0 : a.val = 0) ▸ hidxa ▸ hb_mem j)
        · let i : Fin N := ⟨a.val.val - 1, by have := a.val.isLt; omega⟩
          have hsucc : i.succ = idx j :=
            Fin.ext (by rw [hidxa]; change a.val.val - 1 + 1 = a.val.val; omega)
          have h1 := hgen_arrow (backwardArrow i (hdir_of_succ i (hsucc ▸ hsrc')))
          have hnot : ¬ ((a ≤ ⟨i.succ⟩ ∧ (⟨i.succ⟩ : OrientedPathQuiver N (altDir N b)) ≤ c) ∧
              (a ≤ ⟨i.castSucc⟩ ∧ (⟨i.castSucc⟩ : OrientedPathQuiver N (altDir N b)) ≤ c)) :=
            fun hm ↦ by have : a.val.val ≤ i.val := hm.2.1; change _ ≤ a.val.val - 1 at this; omega
          rw [ite_eq_right hnot] at h1; change eta (genVal i.succ) = 0 at h1; rwa [hsucc] at h1
  · rw [ite_eq_right hsrc, hB j]
    have hmem : genVal (idx j) ∈ gradedAltSub V xi eta b (idx j) :=
      (gen (idx j) : gradedAltSub V xi eta b (idx j)).2
    rw [gradedAltSub_eq_target b (idx j) (by rw [hparity j, decide_eq_false hsrc])] at hmem
    exact hmem.1

private theorem exists_decomp_data_same_univ [FiniteDimensional k E]
    (h : IsGradedSquareZero V xi eta) :
    ∃ (nT nF : ℕ) (aT cT : Fin nT → OrientedPathQuiver N (altDir N true))
      (aF cF : Fin nF → OrientedPathQuiver N (altDir N false))
      (hT : ∀ r, aT r ≤ cT r) (hF : ∀ r, aF r ≤ cF r)
      (_ : gradedAltRep h true ≅ ⨁ fun r ↦ intervalRep k (altDir N true) (aT r) (cT r))
      (_ : gradedAltRep h false ≅ ⨁ fun r ↦ intervalRep k (altDir N false) (aF r) (cF r)),
      (∑ v, Module.finrank k (gradedAltSub V xi eta true v)) =
        ∑ r, (ZigZagInterval.mk' (aT r).val (cT r).val (hT r) true).length ∧
      (∑ v, Module.finrank k (gradedAltSub V xi eta false v)) =
        ∑ r, (ZigZagInterval.mk' (aF r).val (cF r).val (hF r) false).length ∧
      Module.finrank k E =
        (∑ r, (ZigZagInterval.mk' (aT r).val (cT r).val (hT r) true).length) +
        (∑ r, (ZigZagInterval.mk' (aF r).val (cF r).val (hF r) false).length) ∧
      homologyDim xi =
        (∑ r, (ZigZagInterval.mk' (aT r).val (cT r).val (hT r) true).xiHomologyDim) +
        (∑ r, (ZigZagInterval.mk' (aF r).val (cF r).val (hF r) false).xiHomologyDim) ∧
      homologyDim eta =
        (∑ r, (ZigZagInterval.mk' (aT r).val (cT r).val (hT r) true).etaHomologyDim) +
        (∑ r, (ZigZagInterval.mk' (aF r).val (cF r).val (hF r) false).etaHomologyDim) := by
  obtain ⟨nT, aT, cT, hT, ⟨eT⟩⟩ :=
    exists_iso_biproduct_intervalRep (gradedAltRep h true) (gradedAltRep_isFinDim h true)
  obtain ⟨nF, aF, cF, hF, ⟨eF⟩⟩ :=
    exists_iso_biproduct_intervalRep (gradedAltRep h false) (gradedAltRep_isFinDim h false)
  let IT : Fin nT → ZigZagInterval N := fun r ↦ ZigZagInterval.mk' (aT r).val (cT r).val (hT r) true
  let IF : Fin nF → ZigZagInterval N :=
    fun r ↦ ZigZagInterval.mk' (aF r).val (cF r).val (hF r) false
  have hstT := gradedAltRep_iso_stats h true hT eT
  have hstF := gradedAltRep_iso_stats h false hF eF
  have hrng := finrank_range_graded_eq h
  have hdimE : Module.finrank k E = (∑ r, (IT r).length) + (∑ r, (IF r).length) := by
    rw [finrank_E_eq_sum_gradedAltSub h, hstT.1, hstF.1]
  have hrk_xi : Module.finrank k (LinearMap.range xi) =
      (∑ r, (IT r).xiEdgeCount) + (∑ r, (IF r).xiEdgeCount) := by rw [hrng.1, hstT.2.1, hstF.2.1]
  have hrk_eta : Module.finrank k (LinearMap.range eta) =
      (∑ r, (IT r).etaEdgeCount) + (∑ r, (IF r).etaEdgeCount) := by rw [hrng.2, hstT.2.2, hstF.2.2]
  have := sum_homologyDim_add_two_mul IT; have := sum_homologyDim_add_two_mul IF
  have := (homologyDim_eq_finrank_sub_two_mul h.2.2.2.2.2.1).1
  have := (homologyDim_eq_finrank_sub_two_mul h.2.2.2.2.2.2.1).1
  have hxi_eq : homologyDim xi = (∑ r, (IT r).xiHomologyDim) + (∑ r, (IF r).xiHomologyDim) := by
    omega
  have heta_eq : homologyDim eta = (∑ r, (IT r).etaHomologyDim) + (∑ r, (IF r).etaHomologyDim) := by
    omega
  exact ⟨nT, nF, aT, cT, aF, cF, hT, hF, eT, eF, hstT.1, hstF.1, hdimE, hxi_eq, heta_eq⟩

private theorem exists_zigZagInterval_decomposition_same_univ [FiniteDimensional k E]
    (h : IsGradedSquareZero V xi eta) :
    ∃ (n : ℕ) (I : Fin n → ZigZagInterval N),
      Module.finrank k E = ∑ j : Fin n, (I j).length ∧
      homologyDim xi = ∑ j : Fin n, (I j).xiHomologyDim ∧
      homologyDim eta = ∑ j : Fin n, (I j).etaHomologyDim := by
  obtain ⟨nT, nF, aT, cT, aF, cF, hT, hF, _, _, _, _, hdimE, hxi, heta⟩ :=
    exists_decomp_data_same_univ h
  let I : Fin (nT + nF) → ZigZagInterval N := Fin.addCases
    (fun r ↦ ZigZagInterval.mk' (aT r).val (cT r).val (hT r) true)
    (fun r ↦ ZigZagInterval.mk' (aF r).val (cF r).val (hF r) false)
  exact ⟨nT + nF, I, by simpa [I, Fin.sum_univ_add] using hdimE,
    by simpa [I, Fin.sum_univ_add] using hxi, by simpa [I, Fin.sum_univ_add] using heta⟩

private theorem exists_staircaseBasis_same_univ [FiniteDimensional k E]
    (h : IsGradedSquareZero V xi eta) (hxi : homologyDim xi = 1) (heta : homologyDim eta = 1) :
    ∃ (m : ℕ) (_ : m % 2 = 1) (leftForm : Bool) (topIdx : Fin (N + 1)) (_ : m - 1 ≤ topIdx.val)
      (B : Module.Basis (Fin m) k E),
      Module.finrank k E = m ∧
      (∀ j : Fin m, B j ∈ V ⟨topIdx.val - j.val, by omega⟩) ∧
      (∀ j : Fin m,
        if (j.val % 2 = 1) = leftForm then
          xi (B j) = (if hj : 0 < j.val then B ⟨j.val - 1, by omega⟩ else 0) ∧
          eta (B j) = (if hj : j.val + 1 < m then B ⟨j.val + 1, by omega⟩ else 0)
        else
          xi (B j) = 0 ∧ eta (B j) = 0) := by
  obtain ⟨nT, nF, aT, cT, aF, cF, hT, hF, eT, eF, hlenT, hlenF, _, hxi', heta'⟩ :=
    exists_decomp_data_same_univ h
  let IT : Fin nT → ZigZagInterval N := fun r ↦ ZigZagInterval.mk' (aT r).val (cT r).val (hT r) true
  let IF : Fin nF → ZigZagInterval N :=
    fun r ↦ ZigZagInterval.mk' (aF r).val (cF r).val (hF r) false
  have hsum2 : (∑ r, (IT r).xiHomologyDim + ∑ r, (IT r).etaHomologyDim) +
      (∑ r, (IF r).xiHomologyDim + ∑ r, (IF r).etaHomologyDim) = 2 * (nT + nF) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    simp_rw [ZigZagInterval.xiHomologyDim_add_etaHomologyDim, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]; ring
  have hn : nT + nF = 1 := by
    change _ = (∑ r, (IT r).xiHomologyDim) + (∑ r, (IF r).xiHomologyDim) at hxi'
    change _ = (∑ r, (IT r).etaHomologyDim) + (∑ r, (IF r).etaHomologyDim) at heta'
    omega
  have hsub_bot : ∀ (b : Bool) (hzero : ∑ v : Fin (N + 1),
      Module.finrank k (gradedAltSub V xi eta b v) = 0) (v : Fin (N + 1)),
      gradedAltSub V xi eta b v = ⊥ := fun b hzero v ↦ by
    have hv0 := Finset.sum_eq_zero_iff.mp hzero v (Finset.mem_univ v)
    let : Subsingleton (gradedAltSub V xi eta b v) := (Module.finrank_zero_iff (R := k)).mp hv0
    rw [Submodule.eq_bot_iff]; intro x hx; exact congrArg Subtype.val (Subsingleton.elim ⟨x, hx⟩ 0)
  rcases Nat.add_eq_one_iff.mp hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hodd : (IF 0).length % 2 = 1 :=
      (ZigZagInterval.xiHomologyDim_eq_one_and_etaHomologyDim_eq_one_iff (IF 0)).mp
        ⟨by simpa [IF, hxi] using hxi'.symm, by simpa [IF, heta] using heta'.symm⟩
    obtain ⟨lf, top, htop, B, hdim, hmem, hact⟩ :=
      build_staircaseBasis_of_single_interval h false (aF 0) (cF 0) (hF 0)
        (eF ≪≫ biproductUniqueIso _) (hsub_bot true (by simpa using hlenT))
    exact ⟨_, hodd, lf, top, htop, B, hdim, hmem, hact⟩
  · have hodd : (IT 0).length % 2 = 1 :=
      (ZigZagInterval.xiHomologyDim_eq_one_and_etaHomologyDim_eq_one_iff (IT 0)).mp
        ⟨by simpa [IT, hxi] using hxi'.symm, by simpa [IT, heta] using heta'.symm⟩
    obtain ⟨lf, top, htop, B, hdim, hmem, hact⟩ :=
      build_staircaseBasis_of_single_interval h true (aT 0) (cT 0) (hT 0)
        (eT ≪≫ biproductUniqueIso _) (hsub_bot false (by simpa using hlenF))
    exact ⟨_, hodd, lf, top, htop, B, hdim, hmem, hact⟩
end ZigZagDecomp

section GradedZigZagMain
variable {k : Type u} [Field k] {E : Type v} [AddCommGroup E] [Module k E]
  {N : ℕ} {V : Fin (N + 1) → Submodule k E} {xi eta : E →ₗ[k] E}

/-- **Graded zig-zag decomposition theorem**: every finite-dimensional `Fin (N + 1)`-graded
`(ξ, η)`-module with vanishing quadratic products `ξ² = η² = ξη = ηξ = 0` decomposes into a
finite family of alternating zig-zag intervals matching its dimension and homology dimensions. -/
theorem exists_zigZagInterval_decomposition [FiniteDimensional k E]
    (h : IsGradedSquareZero V xi eta) :
    ∃ (n : ℕ) (I : Fin n → ZigZagInterval N),
      Module.finrank k E = ∑ j : Fin n, (I j).length ∧
      homologyDim xi = ∑ j : Fin n, (I j).xiHomologyDim ∧
      homologyDim eta = ∑ j : Fin n, (I j).etaHomologyDim := by
  let e : E ≃ₗ[k] (Fin (Module.finrank k E) → k) := (Module.finBasis k E).equivFun
  obtain ⟨n, I, hdim, hxi, heta⟩ :=
    exists_zigZagInterval_decomposition_same_univ (isGradedSquareZero_map h e)
  rw [← e.finrank_eq] at hdim
  rw [homologyDim_congr_of_comp_eq_zero e h.2.2.2.2.2.1] at hxi
  rw [homologyDim_congr_of_comp_eq_zero e h.2.2.2.2.2.2.1] at heta
  exact ⟨n, I, hdim, hxi, heta⟩

/-- **Single odd zig-zag criterion**: if a finite-dimensional graded `(ξ, η)`-module with vanishing
quadratic products has `dim H(ξ) = 1` and `dim H(η) = 1`, then its zig-zag decomposition consists
of a single odd-length zig-zag interval. -/
theorem exists_single_odd_zigZagInterval_of_homology_eq_one [FiniteDimensional k E]
    (h : IsGradedSquareZero V xi eta) (hxi : homologyDim xi = 1) (heta : homologyDim eta = 1) :
    ∃ I : ZigZagInterval N,
      Module.finrank k E = I.length ∧ I.length % 2 = 1 ∧
      I.xiHomologyDim = 1 ∧ I.etaHomologyDim = 1 := by
  obtain ⟨n, I, hdim, hxi', heta'⟩ := exists_zigZagInterval_decomposition h
  have h2n : 2 * n = 2 := by
    have hsum : ∑ j : Fin n, ((I j).xiHomologyDim + (I j).etaHomologyDim) = 2 := by
      rw [Finset.sum_add_distrib, ← hxi', ← heta', hxi, heta]
    simpa [ZigZagInterval.xiHomologyDim_add_etaHomologyDim, mul_comm] using hsum
  obtain rfl : n = 1 := by omega
  have h1 : (I 0).xiHomologyDim = 1 := by simpa [hxi] using hxi'.symm
  have h2 : (I 0).etaHomologyDim = 1 := by simpa [heta] using heta'.symm
  exact ⟨I 0, by simpa using hdim,
    (ZigZagInterval.xiHomologyDim_eq_one_and_etaHomologyDim_eq_one_iff (I 0)).mp ⟨h1, h2⟩, h1, h2⟩

/-- **Explicit staircase basis extraction**: if a finite-dimensional graded `(ξ, η)`-module with
vanishing quadratic products has `dim H(ξ) = 1` and `dim H(η) = 1`, then `E` admits a homogeneous
staircase basis `B : Fin m → E` of odd length `m` in descending grading `topIdx, ..., topIdx-(m-1)`
on which `ξ` and `η` act as exact zig-zag shifts on sources and vanish on targets. -/
theorem exists_staircaseBasis_of_isGradedSquareZero [FiniteDimensional k E]
    (h : IsGradedSquareZero V xi eta) (hxi : homologyDim xi = 1) (heta : homologyDim eta = 1) :
    ∃ (m : ℕ) (_ : m % 2 = 1) (leftForm : Bool) (topIdx : Fin (N + 1)) (_ : m - 1 ≤ topIdx.val)
      (B : Module.Basis (Fin m) k E),
      Module.finrank k E = m ∧
      (∀ j : Fin m, B j ∈ V ⟨topIdx.val - j.val, by omega⟩) ∧
      (∀ j : Fin m,
        if (j.val % 2 = 1) = leftForm then
          xi (B j) = (if hj : 0 < j.val then B ⟨j.val - 1, by omega⟩ else 0) ∧
          eta (B j) = (if hj : j.val + 1 < m then B ⟨j.val + 1, by omega⟩ else 0)
        else
          xi (B j) = 0 ∧ eta (B j) = 0) := by
  let e : E ≃ₗ[k] (Fin (Module.finrank k E) → k) := (Module.finBasis k E).equivFun
  obtain ⟨m, hodd, lf, top, htop, B', hdim, hmem, hact⟩ :=
    exists_staircaseBasis_same_univ (isGradedSquareZero_map h e)
      ((homologyDim_congr_of_comp_eq_zero e h.2.2.2.2.2.1).trans hxi)
      ((homologyDim_congr_of_comp_eq_zero e h.2.2.2.2.2.2.1).trans heta)
  refine ⟨m, hodd, lf, top, htop, B'.map e.symm, e.finrank_eq.trans hdim, fun j ↦ ?_, fun j ↦ ?_⟩
  · obtain ⟨x, hx, hxe⟩ := hmem j
    rw [Module.Basis.map_apply, ← hxe]
    change e.symm (e x) ∈ V ⟨top.val - j.val, by omega⟩; rwa [e.symm_apply_apply]
  · have hj := hact j
    by_cases hsrc : (j.val % 2 = 1) = lf
    · rw [ite_eq_left hsrc] at hj ⊢
      refine ⟨?_, ?_⟩
      · have h1 := congrArg e.symm hj.1
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h1
        rw [Module.Basis.map_apply, h1]; split_ifs <;> simp [Module.Basis.map_apply]
      · have h2 := congrArg e.symm hj.2
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h2
        rw [Module.Basis.map_apply, h2]; split_ifs <;> simp [Module.Basis.map_apply]
    · rw [ite_eq_right hsrc] at hj ⊢
      have h1 := congrArg e.symm hj.1; have h2 := congrArg e.symm hj.2
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
        map_zero] at h1 h2
      exact ⟨by simpa [Module.Basis.map_apply] using h1,
        by simpa [Module.Basis.map_apply] using h2⟩
end GradedZigZagMain

/-! ### 4. Authentic Witnesses over `ℚ` -/

section Witnesses

/-- Authentic `[Nontrivial]` witness over `ℚ`: on alternating `A_3` (`0 → 1 ← 2`), the full
interval representation `intervalRep ℚ (altDir 2 true) ⟨0⟩ ⟨2⟩` is finite-dimensional,
indecomposable, has endomorphism dimension `1`, and has dimension vector `(1, 1, 1)`. -/
theorem witness_alternating_A3_intervalRep_rat :
    let M := intervalRep ℚ (altDir 2 true) ⟨0⟩ ⟨2⟩
    IsFinDim ℚ (OrientedPathQuiver 2 (altDir 2 true)) M ∧
      Indecomposable M ∧
      Module.finrank ℚ (M ⟶ M) = 1 ∧
      dimVector M ⟨0⟩ = 1 ∧ dimVector M ⟨1⟩ = 1 ∧ dimVector M ⟨2⟩ = 1 := by
  have hle : (⟨0⟩ : OrientedPathQuiver 2 (altDir 2 true)) ≤ ⟨2⟩ := by decide
  refine ⟨isFinDim_intervalRep ℚ (altDir 2 true) ⟨0⟩ ⟨2⟩, indecomposable_intervalRep hle,
    finrank_end_intervalRep hle, ?_, ?_, ?_⟩ <;> simp [dimVector_apply, finrank_intervalRep_obj]

/-- Authentic witness on alternating `A_3`: the interval indicator `(1, 1, 1)` is a Tits root
(`q = 1`), while `(1, 0, 1)` is a non-root (`q = 2`). -/
theorem witness_A3_titsForm_root_and_nonroot :
    titsForm (OrientedPathQuiver 2 (altDir 2 true))
        (intervalIndicator (⟨0⟩ : OrientedPathQuiver 2 (altDir 2 true)) ⟨2⟩) = 1 ∧
      titsForm (OrientedPathQuiver 2 (altDir 2 true))
        (fun v ↦ if v.val = 1 then 0 else 1) = 2 := by
  have hle : (⟨0⟩ : OrientedPathQuiver 2 (altDir 2 true)) ≤ ⟨2⟩ := by decide
  refine ⟨titsForm_intervalIndicator hle, ?_⟩
  let d : OrientedPathQuiver 2 (altDir 2 true) → ℤ := fun v ↦ if v.val = 1 then 0 else 1
  have h := two_mul_titsForm 2 (altDir 2 true) d
  have hval : d ⟨0⟩ ^ 2 + d ⟨Fin.last 2⟩ ^ 2 +
      ∑ i : Fin 2, (d ⟨i.castSucc⟩ - d ⟨i.succ⟩) ^ 2 = 4 := by rw [Fin.sum_univ_two]; norm_num [d]
  linarith

/-- Authentic witness for a length-3 zig-zag interval `[0, 2]` on `A_3`: its vertex length is `3`
and both `ξ`- and `η`-homology dimensions equal `1`. -/
theorem witness_zigZagInterval_staircase_length_three :
    let I : ZigZagInterval 2 := ZigZagInterval.mk' 0 2 (by decide) true
    I.length = 3 ∧ I.xiHomologyDim = 1 ∧ I.etaHomologyDim = 1 := by
  intro I; have hlen : I.length = 3 := rfl
  have h1 : I.xiEdgeCount = 1 := by decide
  have h2 : I.etaEdgeCount = 1 := by decide
  exact ⟨hlen, by simp [ZigZagInterval.xiHomologyDim, hlen, h1],
    by simp [ZigZagInterval.etaHomologyDim, hlen, h2]⟩
end Witnesses
end OrientedPathQuiver
end TauCeti
