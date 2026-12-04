module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import TauCeti.Analysis.Convex.Polyhedron.Extreme

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Common

/-!
# Polyhedral Rank Lemma for Extreme Points

This module proves the polyhedral Rank Lemma (Lau, Ravi, and Singh, Lemma 2.1.4) directly on top of
`TauCeti.polyhedron` and `TauCeti.mem_extremePoints_polyhedron_iff`:

* At every extreme point `x` of a finitely constrained polyhedron `TauCeti.polyhedron f c` in a
  finite-dimensional vector space `E`, the active linear functionals `f '' TauCeti.activeSet f c x`
  span `Module.Dual 𝕜 E`; consequently, their span has dimension `Module.finrank 𝕜 E`, every
  linearly independent subfamily of active constraints has cardinality at most `Module.finrank 𝕜 E`,
  and every maximal linearly independent subfamily of active constraints has cardinality exactly
  `Module.finrank 𝕜 E`.
* For a nonnegative polyhedron `P = {x : n → 𝕜 | (∀ j, c j ≤ f j x) ∧ (∀ i, 0 ≤ x i)}`:
  - At any strictly positive extreme point (`∀ i, 0 < x i`), the active non-coordinate constraints
    `f j x = c j` alone span `(n → 𝕜)*`, so every maximal linearly independent set of active
    constraints has size `Fintype.card n`.
  - At an arbitrary extreme point `x` with support `S = Finset.univ.filter (fun i ↦ x i ≠ 0)`, the
    support-restricted active constraints span `(S → 𝕜)*`, so every maximal linearly independent set
    of support-restricted active constraints has size `S.card`, and the full-space active
    constraints have rank at least `S.card`.

## Main definitions

* `PaperLib.Optimization.nonnegPolyhedron`: the nonnegative polyhedron
  `{x : n → 𝕜 | (∀ j, c j ≤ f j x) ∧ (∀ i, 0 ≤ x i)}`.
* `PaperLib.Optimization.supportRestrictDual`: restriction of a linear functional on `n → 𝕜` to
  the support subspace `S → 𝕜` by zero-extension outside `S`.

## Main results

* `PaperLib.Optimization.span_activeSet_eq_top_of_mem_extremePoints`: active functionals at an
  extreme point of `TauCeti.polyhedron f c` span `Module.Dual 𝕜 E`.
* `PaperLib.Optimization.card_eq_finrank_of_maximal_linearIndependent_active`: every maximal
  linearly independent set of active constraints at an extreme point has cardinality
  `Module.finrank 𝕜 E`.
* `PaperLib.Optimization.rankLemma_pos`: for a strictly positive extreme point of
  `nonnegPolyhedron f c`, every maximal linearly independent set of active constraints `f j x = c j`
  has cardinality `Fintype.card n`.
* `PaperLib.Optimization.rankLemma_support`: for any extreme point `x` of `nonnegPolyhedron f c`
  with support `S`, every maximal linearly independent set of support-restricted active constraints
  has cardinality `S.card`, and
  `S.card ≤ Module.finrank 𝕜 (Submodule.span 𝕜 (f '' activeSet f c x))`.

## References

* L. C. Lau, R. Ravi, and M. Singh, *Iterative Methods in Combinatorial Optimization*, Cambridge
  University Press, 2011, Lemma 2.1.4, ISBN 978-0-521-18943-9.
* A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986, Section 8.5.

## Tags

linear programming, polyhedron, extreme point, rank lemma, iterative rounding
-/

public section

open Set

namespace PaperLib.Optimization

/-! ### Active functional span and Rank Lemma on general polyhedra -/

section GeneralPolyhedron

variable {𝕜 E ι : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
variable [AddCommGroup E] [Module 𝕜 E] [FiniteDimensional 𝕜 E] [Finite ι]

/-- At any extreme point `x` of a finitely constrained polyhedron `TauCeti.polyhedron f c` in a
finite-dimensional vector space `E`, the active functionals span `Module.Dual 𝕜 E`. -/
theorem span_activeSet_eq_top_of_mem_extremePoints {f : ι → Module.Dual 𝕜 E} {c : ι → 𝕜} {x : E}
    (hx : x ∈ extremePoints 𝕜 (TauCeti.polyhedron f c)) :
    Submodule.span 𝕜 (f '' TauCeti.activeSet f c x) = ⊤ := by
  have hker := (TauCeti.mem_extremePoints_polyhedron_iff.mp hx).2
  by_contra hne
  obtain ⟨φ, hφ_ne, hφ_ann⟩ :=
    Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hne) inferInstance
  let w : E := (Module.evalEquiv 𝕜 E).symm φ
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hφ_ne
    have : (Module.evalEquiv 𝕜 E) w = 0 := by rw [hw0, map_zero]
    simpa [w] using this
  have hw_act : ∀ j ∈ TauCeti.activeSet f c x, f j w = 0 := by
    intro j hj
    have hmem : f j ∈ Submodule.span 𝕜 (f '' TauCeti.activeSet f c x) :=
      Submodule.subset_span ⟨j, hj, rfl⟩
    have hzero : φ (f j) = 0 := by
      have : φ (f j) ∈ (Submodule.span 𝕜 (f '' TauCeti.activeSet f c x)).map φ := ⟨f j, hmem, rfl⟩
      rwa [hφ_ann, Submodule.mem_bot] at this
    have heval : f j w = (Module.evalEquiv 𝕜 E w) (f j) := rfl
    rw [heval, (Module.evalEquiv 𝕜 E).apply_symm_apply φ, hzero]
  exact hw_ne (hker w hw_act)

/-- The span of active functionals at an extreme point of `TauCeti.polyhedron f c` has dimension
`Module.finrank 𝕜 E`. -/
theorem finrank_span_activeSet_of_mem_extremePoints {f : ι → Module.Dual 𝕜 E} {c : ι → 𝕜} {x : E}
    (hx : x ∈ extremePoints 𝕜 (TauCeti.polyhedron f c)) :
    Module.finrank 𝕜 (Submodule.span 𝕜 (f '' TauCeti.activeSet f c x)) = Module.finrank 𝕜 E := by
  rw [span_activeSet_eq_top_of_mem_extremePoints hx, finrank_top, Subspace.dual_finrank_eq]

/-- **Polyhedral Rank Lemma (maximal linearly independent active sets)**: at any extreme point `x`
of `TauCeti.polyhedron f c`, every maximal linearly independent subset `s` of active constraint
indices has cardinality `Module.finrank 𝕜 E`. -/
theorem card_eq_finrank_of_maximal_linearIndependent_active [DecidableEq ι]
    {f : ι → Module.Dual 𝕜 E} {c : ι → 𝕜} {x : E}
    (hx : x ∈ extremePoints 𝕜 (TauCeti.polyhedron f c))
    {s : Finset ι} (_hs_sub : (↑s : Set ι) ⊆ TauCeti.activeSet f c x)
    (hs_li : LinearIndependent 𝕜 (fun j : s ↦ f j))
    (hs_max : ∀ j ∈ TauCeti.activeSet f c x, j ∉ s →
      ¬ LinearIndependent 𝕜 (fun i : ↥(insert j s) ↦ f i)) :
    s.card = Module.finrank 𝕜 E := by
  have hspan_top : Submodule.span 𝕜 (Set.range (fun i : s ↦ f i)) = ⊤ := by
    rw [eq_top_iff, ← span_activeSet_eq_top_of_mem_extremePoints hx, Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    by_cases hjs : j ∈ s
    · exact Submodule.subset_span ⟨⟨j, hjs⟩, rfl⟩
    · have hnot : ¬ LinearIndependent 𝕜 (fun i : ↥(insert j s) ↦ f i) := hs_max j hj hjs
      by_contra hnotmem
      apply hnot
      have hnotmem' : f j ∉ Submodule.span 𝕜 (f '' (↑s : Set ι)) := by
        simpa [Set.image_eq_range] using hnotmem
      have hli_on : LinearIndepOn 𝕜 f (↑s : Set ι) := hs_li
      have hins : LinearIndepOn 𝕜 f (insert j (↑s : Set ι)) := hli_on.insert hnotmem'
      rw [← Finset.coe_insert] at hins
      exact hins
  let b : Module.Basis s 𝕜 (Module.Dual 𝕜 E) := Module.Basis.mk hs_li (le_of_eq hspan_top.symm)
  have hcard : Fintype.card s = Module.finrank 𝕜 (Module.Dual 𝕜 E) :=
    (Module.finrank_eq_card_basis b).symm
  rw [Subspace.dual_finrank_eq, Fintype.card_coe] at hcard
  exact hcard

/-- **Polyhedral Rank Lemma (existence of basis)**: at any extreme point `x` of
`TauCeti.polyhedron f c`, there exists a finite subset of active constraints whose functionals form
a linearly independent set of cardinality `Module.finrank 𝕜 E`. -/
theorem exists_linearIndependent_active_card_eq_finrank {f : ι → Module.Dual 𝕜 E} {c : ι → 𝕜}
    {x : E} (hx : x ∈ extremePoints 𝕜 (TauCeti.polyhedron f c)) :
    ∃ s : Finset ι, (↑s : Set ι) ⊆ TauCeti.activeSet f c x ∧
      LinearIndependent 𝕜 (fun j : s ↦ f j) ∧ s.card = Module.finrank 𝕜 E := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  let C : Finset (Finset ι) := Finset.univ.filter fun s ↦
    (↑s : Set ι) ⊆ TauCeti.activeSet f c x ∧ LinearIndependent 𝕜 (fun j : s ↦ f j)
  have hC : C.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp,
    linearIndependent_empty_type⟩⟩
  obtain ⟨s, hsC, hs_max_card⟩ := Finset.exists_max_image C Finset.card hC
  rcases Finset.mem_filter.mp hsC with ⟨_, hs_sub, hs_li⟩
  refine ⟨s, hs_sub, hs_li, card_eq_finrank_of_maximal_linearIndependent_active hx hs_sub hs_li ?_⟩
  intro j hj hjs hli_ins
  have hinsC : insert j s ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by intro i hi; rcases Finset.mem_insert.mp (Finset.mem_coe.mp hi) with rfl | his;
       · exact hj
       · exact hs_sub his, hli_ins⟩
  have hle := hs_max_card (insert j s) hinsC
  rw [Finset.card_insert_of_notMem hjs] at hle
  omega

end GeneralPolyhedron

section GeneralPolyhedronCard

variable {𝕜 E ι : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E] [FiniteDimensional 𝕜 E]

/-- Any linearly independent subset of active constraint indices has cardinality at most
`Module.finrank 𝕜 E`. -/
theorem card_le_finrank_of_linearIndependent_active {f : ι → Module.Dual 𝕜 E}
    {s : Finset ι} (hli : LinearIndependent 𝕜 (fun j : s ↦ f j)) :
    s.card ≤ Module.finrank 𝕜 E := by
  have h := hli.fintype_card_le_finrank
  rw [Subspace.dual_finrank_eq, Fintype.card_coe] at h
  exact h

end GeneralPolyhedronCard

/-! ### Nonnegative polyhedra and support-restricted Rank Lemma (Lau–Ravi–Singh Lemma 2.1.4) -/

section NonnegPolyhedronBase

variable {𝕜 n ι : Type*} [Field 𝕜] [LinearOrder 𝕜]

/-- The nonnegative polyhedron `{x : n → 𝕜 | (∀ j, c j ≤ f j x) ∧ (∀ i, 0 ≤ x i)}`. -/
@[expose] def nonnegPolyhedron (f : ι → Module.Dual 𝕜 (n → 𝕜)) (c : ι → 𝕜) : Set (n → 𝕜) :=
  {x | (∀ j, c j ≤ f j x) ∧ ∀ i, 0 ≤ x i}

/-- Membership characterization for `nonnegPolyhedron`. -/
theorem mem_nonnegPolyhedron_iff {f : ι → Module.Dual 𝕜 (n → 𝕜)} {c : ι → 𝕜} {x : n → 𝕜} :
    x ∈ nonnegPolyhedron f c ↔ (∀ j, c j ≤ f j x) ∧ ∀ i, 0 ≤ x i := Iff.rfl

private def combinedFunc (f : ι → Module.Dual 𝕜 (n → 𝕜)) : ι ⊕ n → Module.Dual 𝕜 (n → 𝕜)
  | Sum.inl j => f j
  | Sum.inr i => LinearMap.proj i

private def combinedBound (c : ι → 𝕜) : ι ⊕ n → 𝕜
  | Sum.inl j => c j
  | Sum.inr _ => 0

private lemma nonnegPolyhedron_eq_polyhedron (f : ι → Module.Dual 𝕜 (n → 𝕜)) (c : ι → 𝕜) :
    nonnegPolyhedron f c = TauCeti.polyhedron (combinedFunc f) (combinedBound c) := by
  ext x
  simp only [nonnegPolyhedron, TauCeti.mem_polyhedron, Set.mem_ofPred_eq, Sum.forall,
    combinedFunc, combinedBound, LinearMap.proj_apply]

end NonnegPolyhedronBase

section NonnegPolyhedron

variable {𝕜 n ι : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
variable [Fintype n] [Finite ι]

/-- **Rank Lemma for strictly positive extreme points** (Lau–Ravi–Singh Lemma 2.1.4): at any
extreme point `x` of `nonnegPolyhedron f c` with `∀ i, 0 < x i`, the active constraints
`f j x = c j` span `(n → 𝕜)*`, and every maximal linearly independent subset of active constraints
has cardinality `Fintype.card n`. -/
theorem rankLemma_pos [DecidableEq ι] {f : ι → Module.Dual 𝕜 (n → 𝕜)} {c : ι → 𝕜} {x : n → 𝕜}
    (hx : x ∈ extremePoints 𝕜 (nonnegPolyhedron f c)) (hpos : ∀ i, 0 < x i) :
    Submodule.span 𝕜 (f '' TauCeti.activeSet f c x) = ⊤ ∧
      (∀ s : Finset ι, (↑s : Set ι) ⊆ TauCeti.activeSet f c x →
        LinearIndependent 𝕜 (fun j : s ↦ f j) →
        (∀ j ∈ TauCeti.activeSet f c x, j ∉ s →
          ¬ LinearIndependent 𝕜 (fun k : ↥(insert j s) ↦ f k)) →
        s.card = Fintype.card n) := by
  have hx' : x ∈ extremePoints 𝕜 (TauCeti.polyhedron (combinedFunc f) (combinedBound c)) := by
    rwa [← nonnegPolyhedron_eq_polyhedron]
  have hker := (TauCeti.mem_extremePoints_polyhedron_iff.mp hx').2
  have hx_mem : x ∈ TauCeti.polyhedron f c := TauCeti.mem_polyhedron.mpr fun j ↦
    (TauCeti.mem_polyhedron.mp (TauCeti.mem_extremePoints_polyhedron_iff.mp hx').1) (Sum.inl j)
  have hx_ext : x ∈ extremePoints 𝕜 (TauCeti.polyhedron f c) := by
    rw [TauCeti.mem_extremePoints_polyhedron_iff]
    refine ⟨hx_mem, fun w hw ↦ hker w ?_⟩
    intro k hk
    cases k with
    | inl j =>
      have hfj : f j x = c j := by
        simpa [TauCeti.mem_activeSet, combinedFunc, combinedBound] using hk
      exact hw j (TauCeti.mem_activeSet.mpr hfj)
    | inr i =>
      have hi0 : x i = 0 := by
        simpa [TauCeti.mem_activeSet, combinedFunc, combinedBound] using hk
      exact absurd hi0 (hpos i).ne'
  refine ⟨span_activeSet_eq_top_of_mem_extremePoints hx_ext, fun s hs_sub hs_li hs_max ↦ ?_⟩
  have hcard := card_eq_finrank_of_maximal_linearIndependent_active hx_ext hs_sub hs_li hs_max
  simpa [Module.finrank_pi] using hcard

/-- Restriction of a linear functional `φ : Module.Dual 𝕜 (n → 𝕜)` to coordinates in `S : Finset n`
by extending `z : S → 𝕜` with zeros outside `S`. -/
@[expose] def supportRestrictDual [DecidableEq n] (S : Finset n) (φ : Module.Dual 𝕜 (n → 𝕜)) :
    Module.Dual 𝕜 (S → 𝕜) where
  toFun z := φ (fun i ↦ if h : i ∈ S then z ⟨i, h⟩ else 0)
  map_add' z₁ z₂ := by
    rw [← map_add]
    congr 1; ext i; by_cases hi : i ∈ S <;> simp [hi]
  map_smul' a z := by
    rw [← map_smul]
    congr 1; ext i; by_cases hi : i ∈ S <;> simp [hi]

/-- **Support-Restricted Rank Lemma** (Lau–Ravi–Singh Lemma 2.1.4): at any extreme point `x` of
`nonnegPolyhedron f c` with support `S = Finset.univ.filter (fun i ↦ x i ≠ 0)`,
1. the support-restricted active functionals span `(S → 𝕜)*`;
2. every maximal linearly independent set of support-restricted active constraints has cardinality
   `S.card`;
3. the full-space active functionals have dimension at least `S.card`. -/
theorem rankLemma_support [DecidableEq n] [DecidableEq ι] {f : ι → Module.Dual 𝕜 (n → 𝕜)}
    {c : ι → 𝕜} {x : n → 𝕜}
    (hx : x ∈ extremePoints 𝕜 (nonnegPolyhedron f c)) :
    let S : Finset n := Finset.univ.filter fun i ↦ x i ≠ 0
    Submodule.span 𝕜 (supportRestrictDual S ∘ f '' TauCeti.activeSet f c x) = ⊤ ∧
      (∀ s : Finset ι, (↑s : Set ι) ⊆ TauCeti.activeSet f c x →
        LinearIndependent 𝕜 (fun j : s ↦ supportRestrictDual S (f j)) →
        (∀ j ∈ TauCeti.activeSet f c x, j ∉ s →
          ¬ LinearIndependent 𝕜 (fun k : ↥(insert j s) ↦ supportRestrictDual S (f k))) →
        s.card = S.card) ∧
      S.card ≤ Module.finrank 𝕜 (Submodule.span 𝕜 (f '' TauCeti.activeSet f c x)) := by
  intro S
  have hx' : x ∈ extremePoints 𝕜 (TauCeti.polyhedron (combinedFunc f) (combinedBound c)) := by
    rwa [← nonnegPolyhedron_eq_polyhedron]
  have hker := (TauCeti.mem_extremePoints_polyhedron_iff.mp hx').2
  have hx_mem : ∀ j, c j ≤ f j x := fun j ↦
    (TauCeti.mem_polyhedron.mp (TauCeti.mem_extremePoints_polyhedron_iff.mp hx').1) (Sum.inl j)
  let xS : S → 𝕜 := fun i ↦ x i.1
  have hlift_x : (fun i : n ↦ if h : i ∈ S then xS ⟨i, h⟩ else 0) = x := by
    ext i; by_cases hi : i ∈ S
    · simp [hi, xS]
    · have hxi : x i = 0 := by simpa [S] using hi
      simp [hi, hxi]
  have hxS_ext : xS ∈ extremePoints 𝕜 (TauCeti.polyhedron (supportRestrictDual S ∘ f) c) := by
    rw [TauCeti.mem_extremePoints_polyhedron_iff]
    refine ⟨TauCeti.mem_polyhedron.mpr fun j ↦ ?_, fun w hw ↦ ?_⟩
    · change c j ≤ f j (fun i ↦ if h : i ∈ S then xS ⟨i, h⟩ else 0)
      rw [hlift_x]; exact hx_mem j
    · let w' : n → 𝕜 := fun i ↦ if h : i ∈ S then w ⟨i, h⟩ else 0
      have hw'_zero : w' = 0 := hker w' fun k hk ↦ by
        cases k with
        | inl j =>
          have hfj : f j x = c j := by
            simpa [TauCeti.mem_activeSet, combinedFunc, combinedBound] using hk
          have hj : j ∈ TauCeti.activeSet (supportRestrictDual S ∘ f) c xS := by
            rw [TauCeti.mem_activeSet]
            change f j (fun i ↦ if h : i ∈ S then xS ⟨i, h⟩ else 0) = c j
            rw [hlift_x]; exact hfj
          exact hw j hj
        | inr i =>
          have hxi : x i = 0 := by
            simpa [TauCeti.mem_activeSet, combinedFunc, combinedBound] using hk
          have hiS : i ∉ S := by simp [S, hxi]
          simp [combinedFunc, w', hiS]
      ext ⟨i, hi⟩
      have := congrFun hw'_zero i
      simpa [w', hi] using this
  have hact_eq : TauCeti.activeSet (supportRestrictDual S ∘ f) c xS = TauCeti.activeSet f c x := by
    ext j
    simp only [TauCeti.mem_activeSet, Function.comp_apply, supportRestrictDual,
      LinearMap.coe_mk, AddHom.coe_mk, hlift_x]
  have hspan_top : Submodule.span 𝕜 (supportRestrictDual S ∘ f '' TauCeti.activeSet f c x) = ⊤ := by
    rw [← hact_eq]; exact span_activeSet_eq_top_of_mem_extremePoints hxS_ext
  refine ⟨hspan_top, fun s hs_sub hs_li hs_max ↦ ?_, ?_⟩
  · have hs_sub' : (↑s : Set ι) ⊆ TauCeti.activeSet (supportRestrictDual S ∘ f) c xS := by
      rwa [hact_eq]
    have hs_max' : ∀ j ∈ TauCeti.activeSet (supportRestrictDual S ∘ f) c xS, j ∉ s →
        ¬ LinearIndependent 𝕜 (fun k : ↥(insert j s) ↦ (supportRestrictDual S ∘ f) k) := by
      intro j hj; exact hs_max j (hact_eq ▸ hj)
    have hcard := card_eq_finrank_of_maximal_linearIndependent_active hxS_ext hs_sub' hs_li hs_max'
    simpa [Module.finrank_pi] using hcard
  · let L : Module.Dual 𝕜 (n → 𝕜) →ₗ[𝕜] Module.Dual 𝕜 (S → 𝕜) :=
      { toFun := supportRestrictDual S
        map_add' := fun φ ψ ↦ by ext z; rfl
        map_smul' := fun a φ ↦ by ext z; rfl }
    have hmap : (Submodule.span 𝕜 (f '' TauCeti.activeSet f c x)).map L = ⊤ := by
      rw [Submodule.map_span, ← Set.image_comp]
      exact hspan_top
    have hle := Submodule.finrank_map_le L (Submodule.span 𝕜 (f '' TauCeti.activeSet f c x))
    rw [hmap, finrank_top, Subspace.dual_finrank_eq, Module.finrank_pi, Fintype.card_coe] at hle
    exact hle

end NonnegPolyhedron

end PaperLib.Optimization
