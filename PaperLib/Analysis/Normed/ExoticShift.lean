module

public import PaperLib.Analysis.UnconditionalBasisRigidity.Equivalence
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

import Mathlib.Analysis.Normed.Module.Complemented
import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import TauCeti.Analysis.Fredholm.ClosedRange
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Topology.Algebra.Module.Complement

/-!
# Indecomposable Spaces, Shift Schauder Bases, Ferenczi's Lemma, and Exotic Shift Spaces

This module develops the functional-analytic foundations for indecomposable Banach spaces,
multiplicity-`k₀` shift operators on classical Schauder bases, Ferenczi's non-closed-range lemma
under logarithmic block estimates, and the Gowers--Maurey / Gowers exotic Banach-space statements:

1. **Indecomposable normed spaces** (`PaperLib.Analysis.Normed.IsIndecomposable`): a topological
   module `X` over a division ring `𝕜` is *indecomposable* if every topologically complemented
   submodule `W ≤ X` is either finite-dimensional (`FiniteDimensional 𝕜 W`) or
   finite-codimensional (`FiniteDimensional 𝕜 (X ⧸ W)`). We establish `_def`, `_iff`,
   topological-complement equivalence
   (`PaperLib.Analysis.Normed.isIndecomposable_iff_forall_isTopCompl`), invariance under continuous
   linear equivalences (`PaperLib.Analysis.Normed.isIndecomposable_congr`), and (under standard
   Lean axioms) positive and negative `[Nontrivial]` witnesses: finite-dimensional spaces
   (`PaperLib.Analysis.Normed.isIndecomposable_self` on `𝕜`) and non-indecomposable products
   `E × F` of infinite-dimensional spaces, specialized to `ℓ²(ℕ, 𝕜)`
   (`PaperLib.Analysis.Normed.not_isIndecomposable_lp_two`).
2. **Shift pairs on Schauder bases and Fredholm index**: for any classical `b : SchauderBasis 𝕜 X`
   and bounded `k₀`-fold right/left shift operators `R L : X →L[𝕜] X` (`R (b n) = b (n + k₀)`,
   `L (b j) = 0` for `j < k₀`, `L (b (n + k₀)) = b n`), we prove under standard Lean axioms that
   `L.comp R = id`, `R.comp L = id - b.proj k₀`, `L.ker = (b.proj k₀).toLinearMap.range`,
   `Module.finrank 𝕜 L.ker = k₀`, and on Banach spaces over `[RCLike 𝕜]` both `L` and `R` are
   Fredholm with `L.index = (k₀ : ℤ)` and `R.index = -(k₀ : ℤ)` (and `R = id`, `L = id` for
   `k₀ = 0`).
3. **Ferenczi's non-closed-range lemma** (`PaperLib.Analysis.Normed.ferenczi_id_sub_leftShift`): in
   Lean with standard axioms, for any Banach space `X` over `[RCLike 𝕜]` with a normalized
   `b : SchauderBasis 𝕜 X`, bounded `k₀`-fold left shift `L` (`1 ≤ k₀`), and lower
   `Real.logb 2 (n + 1)`-estimate on consecutive block vectors
   (`PaperLib.Analysis.Normed.HasLowerLogTwoEstimate b`), the operator `id - L` is injective, not
   bounded below, and its range is not closed in `X`.
4. **Exotic Banach-space predicates and literature statements**:
   - `PaperLib.Analysis.Normed.IsGowersMaureyShiftSpace 𝕜 k₀ X`: the `k₀`-fold Gowers--Maurey
     shift space predicate bundling clauses (i)--(v) of Gowers--Maurey (1997), paired with proofs
     under standard Lean axioms of infinite dimensionality, Fredholmness of `L_{k₀}` of index `k₀`,
     and Ferenczi's lemma.
   - `PaperLib.Analysis.Normed.GowersMaureyShiftStatement 𝕜`: existence of a `k₀`-fold
     Gowers--Maurey shift Banach space over `𝕜` for every `k₀ : ℕ`.
   - `PaperLib.Analysis.Normed.GowersHyperplaneStatement 𝕜`: Gowers' (1994) existence of an
     infinite-dimensional Banach space over `𝕜` with an `ℕ`-indexed unconditional Schauder basis
     that is not isomorphic to any proper closed subspace, paired with the theorem under standard
     Lean axioms
     `PaperLib.Analysis.Normed.isFredholm_index_eq_zero_of_forall_proper_subspace_isEmpty_equiv`
     proving that every Fredholm endomorphism on a space not isomorphic to any proper closed
     subspace has index `0`.

## Main declarations

- `PaperLib.Analysis.Normed.IsIndecomposable`,
  `PaperLib.Analysis.Normed.isIndecomposable_def`,
  `PaperLib.Analysis.Normed.isIndecomposable_iff`,
  `PaperLib.Analysis.Normed.isIndecomposable_iff_forall_isTopCompl`,
  `PaperLib.Analysis.Normed.IsIndecomposable.of_continuousLinearEquiv`,
  `PaperLib.Analysis.Normed.isIndecomposable_congr`,
  `PaperLib.Analysis.Normed.isIndecomposable_of_finiteDimensional`,
  `PaperLib.Analysis.Normed.isIndecomposable_self`,
  `PaperLib.Analysis.Normed.not_isIndecomposable_prod`,
  `PaperLib.Analysis.Normed.not_isIndecomposable_lp_two`
- `PaperLib.Analysis.Normed.IsShiftPair`,
  `PaperLib.Analysis.Normed.HasLowerLogTwoEstimate`,
  `PaperLib.Analysis.Normed.hasLowerLogTwoEstimate_def`,
  `PaperLib.Analysis.Normed.IsShiftPair.id`,
  `PaperLib.Analysis.Normed.IsShiftPair.comp_left_right`,
  `PaperLib.Analysis.Normed.IsShiftPair.comp_right_left`,
  `PaperLib.Analysis.Normed.IsShiftPair.ker_leftShift`,
  `PaperLib.Analysis.Normed.IsShiftPair.finrank_ker_leftShift`,
  `PaperLib.Analysis.Normed.IsShiftPair.isFredholm_leftShift`,
  `PaperLib.Analysis.Normed.IsShiftPair.index_leftShift`,
  `PaperLib.Analysis.Normed.IsShiftPair.isFredholm_rightShift`,
  `PaperLib.Analysis.Normed.IsShiftPair.index_rightShift`,
  `PaperLib.Analysis.Normed.ferenczi_id_sub_leftShift`
- `PaperLib.Analysis.Normed.isFredholm_index_eq_zero_of_forall_proper_subspace_isEmpty_equiv`
- `PaperLib.Analysis.Normed.IsGowersMaureyShiftSpace`,
  `PaperLib.Analysis.Normed.isGowersMaureyShiftSpace_def`,
  `PaperLib.Analysis.Normed.isGowersMaureyShiftSpace_iff`,
  `PaperLib.Analysis.Normed.IsGowersMaureyShiftSpace.not_finiteDimensional`,
  `PaperLib.Analysis.Normed.IsGowersMaureyShiftSpace.exists_leftShift_isFredholm_and_ferenczi`,
  `PaperLib.Analysis.Normed.GowersMaureyShiftStatement`,
  `PaperLib.Analysis.Normed.gowersMaureyShiftStatement_def`,
  `PaperLib.Analysis.Normed.gowersMaureyShiftStatement_iff`,
  `PaperLib.Analysis.Normed.GowersHyperplaneStatement`,
  `PaperLib.Analysis.Normed.gowersHyperplaneStatement_def`,
  `PaperLib.Analysis.Normed.gowersHyperplaneStatement_iff`

## References

* W. T. Gowers and B. Maurey, *The unconditional basic sequence problem*, J. Amer. Math. Soc. **6**
  (1993), 851--874, DOI: `10.1090/s0894-0347-1993-1201238-0`.
* W. T. Gowers, *A solution to Banach's hyperplane problem*, Bull. London Math. Soc. **26**
  (1994), 523--530, DOI: `10.1112/blms/26.6.523`.
* W. T. Gowers and B. Maurey, *Banach spaces with small spaces of operators*, Math. Ann. **307**
  (1997), 543--568, DOI: `10.1007/s002080050050`.
* V. Ferenczi, *Uniqueness of complex structure and real hereditarily indecomposable Banach
  spaces*, Adv. Math. **213** (2007), 415--437.
* S. A. Argyros and S. Todorcevic, *Ramsey Methods in Analysis*, Birkhäuser Basel, 2005,
  DOI: `10.1007/3-7643-7360-1`.
* J. Diestel, *Sequences and Series in Banach Spaces*, Springer, 1984,
  DOI: `10.1007/978-1-4612-5200-9`.
-/

public section

noncomputable section

open Filter Finset Function Module Set Submodule Topology
open scoped BigOperators ENNReal NNReal lp

/-! ### Section 1: Indecomposable Normed Spaces and Witnesses (under standard Lean axioms) -/

namespace PaperLib.Analysis.Normed

section IndecomposableDefs

/-- A topological module `X` over a division ring `𝕜` is **indecomposable** if every topologically
complemented submodule `W ≤ X` is either finite-dimensional (`FiniteDimensional 𝕜 W`) or
finite-codimensional (`FiniteDimensional 𝕜 (X ⧸ W)`). -/
def IsIndecomposable (𝕜 X : Type*) [DivisionRing 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] : Prop :=
  ∀ W : Submodule 𝕜 X, W.ClosedComplemented →
    FiniteDimensional 𝕜 W ∨ FiniteDimensional 𝕜 (X ⧸ W)

/-- Defining formula for `PaperLib.Analysis.Normed.IsIndecomposable`. -/
theorem isIndecomposable_def (𝕜 X : Type*) [DivisionRing 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] :
    IsIndecomposable 𝕜 X =
      ∀ W : Submodule 𝕜 X, W.ClosedComplemented →
        FiniteDimensional 𝕜 W ∨ FiniteDimensional 𝕜 (X ⧸ W) :=
  (rfl)

/-- Equivalence characterization of `PaperLib.Analysis.Normed.IsIndecomposable`. -/
theorem isIndecomposable_iff (𝕜 X : Type*) [DivisionRing 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] :
    IsIndecomposable 𝕜 X ↔
      ∀ W : Submodule 𝕜 X, W.ClosedComplemented →
        FiniteDimensional 𝕜 W ∨ FiniteDimensional 𝕜 (X ⧸ W) :=
  Iff.rfl

end IndecomposableDefs

section IndecomposableAPI

variable {𝕜 X Y : Type*} [DivisionRing 𝕜]
  [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
  [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y]

/-- In a topological add-group, `IsIndecomposable 𝕜 X` is equivalent to requiring that in every
topological direct-sum decomposition `X = U ⊕ V` (`U.IsTopCompl V`), at least one of `U` or `V` is
finite-dimensional. -/
theorem isIndecomposable_iff_forall_isTopCompl :
    IsIndecomposable 𝕜 X ↔
      ∀ U V : Submodule 𝕜 X, U.IsTopCompl V → FiniteDimensional 𝕜 U ∨ FiniteDimensional 𝕜 V := by
  refine ⟨fun h U V hUV ↦ ?_, fun h W hW ↦ ?_⟩
  · rcases h U hUV.closedComplemented with hU | hquot
    · exact Or.inl hU
    · exact Or.inr (Submodule.quotientEquivOfIsCompl U V hUV.isCompl).finiteDimensional
  · obtain ⟨V, hWV⟩ := hW.exists_isTopCompl
    rcases h W V hWV with hWfin | hVfin
    · exact Or.inl hWfin
    · exact Or.inr (Submodule.quotientEquivOfIsCompl W V hWV.isCompl).symm.finiteDimensional

/-- Indecomposability is preserved by continuous linear equivalences. -/
theorem IsIndecomposable.of_continuousLinearEquiv (hX : IsIndecomposable 𝕜 X) (e : X ≃L[𝕜] Y) :
    IsIndecomposable 𝕜 Y := by
  intro W hW
  let W₀ : Submodule 𝕜 X := W.map e.symm.toLinearMap
  have hW₀ : W₀.ClosedComplemented := hW.map e.symm
  rcases hX W₀ hW₀ with hfin | hcofin
  · exact Or.inl (Module.Finite.equiv (e.symm.toLinearEquiv.submoduleMap W).symm)
  · have hmap : W₀.map e.toLinearMap = W := by
      ext y
      simp only [W₀, Submodule.mem_map]
      exact ⟨fun ⟨x, ⟨z, hz, hzx⟩, hxy⟩ ↦ by
        have hzy : z = y := by
          calc z = e (e.symm z) := (e.apply_symm_apply z).symm
            _ = e x := congrArg e hzx
            _ = y := hxy
        rwa [← hzy],
        fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩
    exact Or.inr (Module.Finite.equiv (Submodule.Quotient.equiv W₀ W e.toLinearEquiv hmap))

/-- Continuous linear equivalences preserve indecomposability in both directions. -/
theorem isIndecomposable_congr (e : X ≃L[𝕜] Y) :
    IsIndecomposable 𝕜 X ↔ IsIndecomposable 𝕜 Y :=
  ⟨fun h ↦ h.of_continuousLinearEquiv e, fun h ↦ h.of_continuousLinearEquiv e.symm⟩

/-- Every finite-dimensional topological vector space over a division ring is indecomposable. -/
theorem isIndecomposable_of_finiteDimensional [FiniteDimensional 𝕜 X] :
    IsIndecomposable 𝕜 X := fun _ _ ↦ Or.inl inferInstance

/-- Product obstruction: the Cartesian product `X × Y` of two infinite-dimensional topological
modules is never indecomposable. -/
theorem not_isIndecomposable_prod
    (hX : ¬ FiniteDimensional 𝕜 X) (hY : ¬ FiniteDimensional 𝕜 Y) :
    ¬ IsIndecomposable 𝕜 (X × Y) := by
  intro hind
  let inl := ContinuousLinearMap.inl 𝕜 X Y
  let fst := ContinuousLinearMap.fst 𝕜 X Y
  have hUV : inl.range.IsTopCompl fst.ker :=
    inl.isTopCompl_range_ker_of_leftInverse fst fun _ ↦ rfl
  rcases (isIndecomposable_iff_forall_isTopCompl.1 hind) inl.range fst.ker hUV with hU | hV
  · let eU : X ≃ₗ[𝕜] inl.range :=
      LinearEquiv.ofInjective (LinearMap.inl 𝕜 X Y) fun _ _ h ↦ (Prod.mk.inj h).1
    exact hX (Module.Finite.equiv eU.symm)
  · let eV : Y ≃ₗ[𝕜] fst.ker :=
      { toFun := fun y ↦ ⟨(0, y), rfl⟩
        invFun := fun z ↦ z.1.2
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨x, y⟩, hx⟩ ↦ by
          have hx0 : x = 0 := hx
          subst hx0; rfl
        map_add' := fun _ _ ↦ by apply Subtype.ext; simp
        map_smul' := fun _ _ ↦ by apply Subtype.ext; simp }
    exact hY (Module.Finite.equiv eV.symm)

end IndecomposableAPI

section IndecomposableLpWitness

/-- Positive `[Nontrivial]` witness: any division ring `𝕜` equipped with a topology is
indecomposable as a `1`-dimensional module over itself. -/
theorem isIndecomposable_self (𝕜 : Type*) [DivisionRing 𝕜] [TopologicalSpace 𝕜] :
    IsIndecomposable 𝕜 𝕜 :=
  isIndecomposable_of_finiteDimensional

/-- Negative `[Nontrivial]` witness: the separable Hilbert sequence space `ℓ²(ℕ, 𝕜)` over `ℝ` or `ℂ`
is not indecomposable, as splitting `ℕ` into `ℕ ⊕ ℕ` gives `ℓ²(ℕ, 𝕜) ≃L[𝕜] ℓ²(ℕ, 𝕜) × ℓ²(ℕ, 𝕜)`
with two infinite-dimensional summands. -/
theorem not_isIndecomposable_lp_two (𝕜 : Type*) [RCLike 𝕜] :
    ¬ IsIndecomposable 𝕜 ℓ^2(ℕ, 𝕜) := by
  have : Fact ((1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have h2top : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  have hinf : ¬ FiniteDimensional 𝕜 ℓ^2(ℕ, 𝕜) := fun _ ↦
    Module.Finite.not_linearIndependent_of_infinite _
      (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) h2top).linearIndependent
  let σ : ℕ ⊕ ℕ ≃ ℕ := Equiv.natSumNatEquivNat
  have hinjL : (Set.univ : Set ℕ).InjOn (fun n ↦ σ (Sum.inl n)) :=
    fun _ _ _ _ h ↦ Sum.inl.inj (σ.injective h)
  have hinjR : (Set.univ : Set ℕ).InjOn (fun n ↦ σ (Sum.inr n)) :=
    fun _ _ _ _ h ↦ Sum.inr.inj (σ.injective h)
  let sL : Set ℕ := {m | ∃ n, σ (Sum.inl n) = m}
  let sR : Set ℕ := {m | ∃ n, σ (Sum.inr n) = m}
  let gL : ℕ → ℕ := fun m ↦ match σ.symm m with | Sum.inl n => n | Sum.inr n => n
  have hgL : sL.InjOn gL := by
    rintro m₁ ⟨n₁, rfl⟩ m₂ ⟨n₂, rfl⟩ h; simp only [gL, Equiv.symm_apply_apply] at h; rw [h]
  have hgR : sR.InjOn gL := by
    rintro m₁ ⟨n₁, rfl⟩ m₂ ⟨n₂, rfl⟩ h; simp only [gL, Equiv.symm_apply_apply] at h; rw [h]
  let fstSeq : ℓ^2(ℕ, 𝕜) →ₗ[𝕜] ℓ^2(ℕ, 𝕜) :=
    { toFun := fun x ↦ ⟨Set.univ.indicator ((x : ℕ → 𝕜) ∘ fun n ↦ σ (Sum.inl n)),
        (lp.memℓp x).indicator_comp hinjL⟩
      map_add' := fun x y ↦ by ext n; simp [Set.indicator_univ]; rfl
      map_smul' := fun c x ↦ by ext n; simp [Set.indicator_univ] }
  let sndSeq : ℓ^2(ℕ, 𝕜) →ₗ[𝕜] ℓ^2(ℕ, 𝕜) :=
    { toFun := fun x ↦ ⟨Set.univ.indicator ((x : ℕ → 𝕜) ∘ fun n ↦ σ (Sum.inr n)),
        (lp.memℓp x).indicator_comp hinjR⟩
      map_add' := fun x y ↦ by ext n; simp [Set.indicator_univ]; rfl
      map_smul' := fun c x ↦ by ext n; simp [Set.indicator_univ] }
  let splitCLM : ℓ^2(ℕ, 𝕜) →L[𝕜] ℓ^2(ℕ, 𝕜) × ℓ^2(ℕ, 𝕜) :=
    (fstSeq.mkContinuous 1 fun x ↦ by
      rw [one_mul]; exact lp.norm_le_of_forall_eq_indicator_comp hinjL fun _ ↦ rfl).prod
    (sndSeq.mkContinuous 1 fun x ↦ by
      rw [one_mul]; exact lp.norm_le_of_forall_eq_indicator_comp hinjR fun _ ↦ rfl)
  let inlSeq : ℓ^2(ℕ, 𝕜) →ₗ[𝕜] ℓ^2(ℕ, 𝕜) :=
    { toFun := fun x ↦ ⟨sL.indicator (fun m ↦ x (gL m)), (lp.memℓp x).indicator_comp hgL⟩
      map_add' := fun x y ↦ by
        ext m; change sL.indicator (fun k ↦ (x + y : ℓ^2(ℕ, 𝕜)) (gL k)) m =
          sL.indicator (fun k ↦ x (gL k)) m + sL.indicator (fun k ↦ y (gL k)) m
        by_cases hm : m ∈ sL <;> simp [hm]
      map_smul' := fun c x ↦ by
        ext m; change sL.indicator (fun k ↦ (c • x : ℓ^2(ℕ, 𝕜)) (gL k)) m =
          c * sL.indicator (fun k ↦ x (gL k)) m
        by_cases hm : m ∈ sL <;> simp [hm] }
  let inrSeq : ℓ^2(ℕ, 𝕜) →ₗ[𝕜] ℓ^2(ℕ, 𝕜) :=
    { toFun := fun x ↦ ⟨sR.indicator (fun m ↦ x (gL m)), (lp.memℓp x).indicator_comp hgR⟩
      map_add' := fun x y ↦ by
        ext m; change sR.indicator (fun k ↦ (x + y : ℓ^2(ℕ, 𝕜)) (gL k)) m =
          sR.indicator (fun k ↦ x (gL k)) m + sR.indicator (fun k ↦ y (gL k)) m
        by_cases hm : m ∈ sR <;> simp [hm]
      map_smul' := fun c x ↦ by
        ext m; change sR.indicator (fun k ↦ (c • x : ℓ^2(ℕ, 𝕜)) (gL k)) m =
          c * sR.indicator (fun k ↦ x (gL k)) m
        by_cases hm : m ∈ sR <;> simp [hm] }
  let mergeCLM : ℓ^2(ℕ, 𝕜) × ℓ^2(ℕ, 𝕜) →L[𝕜] ℓ^2(ℕ, 𝕜) :=
    (inlSeq.mkContinuous 1 fun x ↦ by
      rw [one_mul]; exact lp.norm_le_of_forall_eq_indicator_comp hgL fun _ ↦ rfl).coprod
    (inrSeq.mkContinuous 1 fun x ↦ by
      rw [one_mul]; exact lp.norm_le_of_forall_eq_indicator_comp hgR fun _ ↦ rfl)
  let e : ℓ^2(ℕ, 𝕜) ≃L[𝕜] ℓ^2(ℕ, 𝕜) × ℓ^2(ℕ, 𝕜) :=
    ContinuousLinearEquiv.equivOfInverse splitCLM mergeCLM
      (fun x ↦ by
        ext m
        change (inlSeq (fstSeq x) : ℕ → 𝕜) m + (inrSeq (sndSeq x) : ℕ → 𝕜) m = (x : ℕ → 𝕜) m
        rcases hσ : σ.symm m with n | n
        · have hm_eq : σ (Sum.inl n) = m := by rw [← hσ, σ.apply_symm_apply]
          have hmL : m ∈ sL := ⟨n, hm_eq⟩
          have hmR : m ∉ sR := fun ⟨k, hk⟩ ↦ by
            have := hσ.symm.trans (congrArg σ.symm hk.symm); simp at this
          simp [inlSeq, inrSeq, fstSeq, Set.indicator_of_mem hmL, Set.indicator_of_notMem hmR,
            gL, hσ, hm_eq]
        · have hm_eq : σ (Sum.inr n) = m := by rw [← hσ, σ.apply_symm_apply]
          have hmR : m ∈ sR := ⟨n, hm_eq⟩
          have hmL : m ∉ sL := fun ⟨k, hk⟩ ↦ by
            have := hσ.symm.trans (congrArg σ.symm hk.symm); simp at this
          simp [inlSeq, inrSeq, sndSeq, Set.indicator_of_mem hmR, Set.indicator_of_notMem hmL,
            gL, hσ, hm_eq])
      (fun ⟨x, y⟩ ↦ by
        refine Prod.ext (by
          ext n
          have hmL : σ (Sum.inl n) ∈ sL := ⟨n, rfl⟩
          have hmR : σ (Sum.inl n) ∉ sR := fun ⟨k, hk⟩ ↦ Sum.inl_ne_inr (σ.injective hk.symm)
          change Set.univ.indicator ((inlSeq x + inrSeq y : ℓ^2(ℕ, 𝕜)) ∘ fun k ↦ σ (Sum.inl k)) n =
            x n
          rw [Set.indicator_univ, Function.comp_apply, lp.coeFn_add, Pi.add_apply]
          simp [inlSeq, inrSeq, Set.indicator_of_mem hmL, Set.indicator_of_notMem hmR, gL]) (by
          ext n
          have hmR : σ (Sum.inr n) ∈ sR := ⟨n, rfl⟩
          have hmL : σ (Sum.inr n) ∉ sL := fun ⟨k, hk⟩ ↦ Sum.inr_ne_inl (σ.injective hk.symm)
          change Set.univ.indicator ((inlSeq x + inrSeq y : ℓ^2(ℕ, 𝕜)) ∘ fun k ↦ σ (Sum.inr k)) n =
            y n
          rw [Set.indicator_univ, Function.comp_apply, lp.coeFn_add, Pi.add_apply]
          simp [inlSeq, inrSeq, Set.indicator_of_mem hmR, Set.indicator_of_notMem hmL, gL]))
  rw [isIndecomposable_congr e]
  exact not_isIndecomposable_prod hinf hinf

end IndecomposableLpWitness

/-! ### Section 2: Shift Pairs on Schauder Bases and Ferenczi's Non-Closed-Range Lemma -/

section ShiftPair

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A pair of continuous linear operators `(R, L)` on `X` is a **`k₀`-fold shift pair** with respect
to a classical `b : SchauderBasis 𝕜 X` if `R` shifts every basis vector forward by `k₀` indices
(`R (b n) = b (n + k₀)`) and `L` annihilates the first `k₀` basis vectors while shifting higher
basis vectors backward by `k₀` (`L (b j) = 0` for `j < k₀` and `L (b (n + k₀)) = b n`). -/
structure IsShiftPair (b : SchauderBasis 𝕜 X) (k₀ : ℕ) (R L : X →L[𝕜] X) : Prop where
  /-- Action of the right shift `R` on basis vectors. -/
  map_rightShift (n : ℕ) : R (b n) = b (n + k₀)
  /-- Annihilation of the initial `k₀` basis vectors by the left shift `L`. -/
  map_leftShift_lt {j : ℕ} (hj : j < k₀) : L (b j) = 0
  /-- Backward-shift action of `L` on basis vectors of index `n + k₀`. -/
  map_leftShift_add (n : ℕ) : L (b (n + k₀)) = b n

namespace IsShiftPair

variable {b : SchauderBasis 𝕜 X} {k₀ : ℕ} {R L : X →L[𝕜] X}

/-- The pair `(ContinuousLinearMap.id 𝕜 X, ContinuousLinearMap.id 𝕜 X)` is a `0`-fold shift
pair for every classical Schauder basis `b : SchauderBasis 𝕜 X`. -/
@[simp]
theorem id (b : SchauderBasis 𝕜 X) :
    IsShiftPair b 0 (ContinuousLinearMap.id 𝕜 X) (ContinuousLinearMap.id 𝕜 X) where
  map_rightShift n := by simp
  map_leftShift_lt hj := absurd hj (Nat.not_lt_zero _)
  map_leftShift_add n := by simp

/-- The left shift `L` is a left inverse to the right shift `R`: `L ∘ R = id`. -/
theorem comp_left_right (h : IsShiftPair b k₀ R L) :
    L.comp R = ContinuousLinearMap.id 𝕜 X := by
  refine ContinuousLinearMap.ext_on b.dense_span fun y hy ↦ ?_
  rcases hy with ⟨n, rfl⟩
  simp [h.map_rightShift, h.map_leftShift_add]

/-- Pointwise left-inverse identity `L (R x) = x`. -/
theorem leftShift_rightShift (h : IsShiftPair b k₀ R L) (x : X) : L (R x) = x :=
  DFunLike.congr_fun h.comp_left_right x

/-- The composition `R ∘ L` equals `id - b.proj k₀`. -/
theorem comp_right_left (h : IsShiftPair b k₀ R L) :
    R.comp L = ContinuousLinearMap.id 𝕜 X - b.proj k₀ := by
  refine ContinuousLinearMap.ext_on b.dense_span fun y hy ↦ ?_
  rcases hy with ⟨m, rfl⟩
  change R (L (b m)) = b m - b.proj k₀ (b m)
  rw [b.proj_apply_basis_mem]
  by_cases hm : m < k₀
  · simp [hm, h.map_leftShift_lt hm]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hm)
    have hnot : ¬ k₀ + n < k₀ := by omega
    have hcomm : k₀ + n = n + k₀ := Nat.add_comm k₀ n
    rw [ite_eq_right_iff.2 fun hlt ↦ absurd hlt hnot, sub_zero, hcomm,
      h.map_leftShift_add, h.map_rightShift]

/-- For `k₀ = 0`, both operators in a `0`-fold shift pair equal `ContinuousLinearMap.id 𝕜 X`. -/
theorem eq_id_of_zero (h : IsShiftPair b 0 R L) :
    R = ContinuousLinearMap.id 𝕜 X ∧ L = ContinuousLinearMap.id 𝕜 X := by
  have hR : R = ContinuousLinearMap.id 𝕜 X := by
    refine ContinuousLinearMap.ext_on b.dense_span fun y hy ↦ ?_
    rcases hy with ⟨n, rfl⟩
    simpa using h.map_rightShift n
  have hL : L = ContinuousLinearMap.id 𝕜 X := by
    calc L = L.comp (ContinuousLinearMap.id 𝕜 X) := rfl
      _ = L.comp R := by rw [hR]
      _ = ContinuousLinearMap.id 𝕜 X := h.comp_left_right
  exact ⟨hR, hL⟩

/-- Surjectivity of the left shift `L`. -/
theorem surjective_leftShift (h : IsShiftPair b k₀ R L) : Function.Surjective L :=
  Function.LeftInverse.surjective h.leftShift_rightShift

/-- Injectivity of the right shift `R`. -/
theorem injective_rightShift (h : IsShiftPair b k₀ R L) : Function.Injective R :=
  Function.LeftInverse.injective h.leftShift_rightShift

/-- The kernel of `L` is the range of the `k₀`-th basis projection `b.proj k₀`. -/
theorem ker_leftShift (h : IsShiftPair b k₀ R L) :
    L.ker = (b.proj k₀).toLinearMap.range := by
  apply le_antisymm
  · intro x hx
    have hx0 : L x = 0 := hx
    have hRL : R (L x) = x - b.proj k₀ x := DFunLike.congr_fun h.comp_right_left x
    rw [hx0, map_zero] at hRL
    exact ⟨x, (sub_eq_zero.1 hRL.symm).symm⟩
  · rw [b.range_proj_eq_span, Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_range] at hj
    exact LinearMap.mem_ker.2 (h.map_leftShift_lt hj)

/-- The kernel of `L` is finite-dimensional of dimension `k₀`. -/
theorem finrank_ker_leftShift (h : IsShiftPair b k₀ R L) :
    Module.finrank 𝕜 L.ker = k₀ := by
  rw [h.ker_leftShift, b.finrank_range_proj]

/-- Finite-dimensionality of `L.ker`. -/
theorem finiteDimensional_ker_leftShift (h : IsShiftPair b k₀ R L) :
    FiniteDimensional 𝕜 L.ker := by
  rw [h.ker_leftShift, b.range_proj_eq_span]
  exact FiniteDimensional.span_of_finite 𝕜 ((Finset.range k₀).finite_toSet.image b)

/-- The range of `R` is the kernel of `b.proj k₀`. -/
theorem range_rightShift (h : IsShiftPair b k₀ R L) :
    R.range = (b.proj k₀).ker := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    have hproj : (b.proj k₀).comp R = 0 := by
      refine ContinuousLinearMap.ext_on b.dense_span fun y hy ↦ ?_
      rcases hy with ⟨n, rfl⟩
      change b.proj k₀ (R (b n)) = 0
      rw [h.map_rightShift, b.proj_apply_basis_mem, ite_eq_right_iff.2 fun hlt ↦ by omega]
    exact DFunLike.congr_fun hproj x
  · intro x hx
    have hx0 : b.proj k₀ x = 0 := hx
    have hRL : R (L x) = x - b.proj k₀ x := DFunLike.congr_fun h.comp_right_left x
    rw [hx0, sub_zero] at hRL
    exact ⟨L x, hRL⟩

/-- The Fredholm index of the left shift `L` equals `(k₀ : ℤ)` for every `k₀ : ℕ`. -/
theorem index_leftShift (h : IsShiftPair b k₀ R L) :
    L.index = (k₀ : ℤ) := by
  rw [L.index_of_surjective h.surjective_leftShift, h.finrank_ker_leftShift]

/-- The Fredholm index of the right shift `R` equals `-(k₀ : ℤ)` for every `k₀ : ℕ`. -/
theorem index_rightShift (h : IsShiftPair b k₀ R L) :
    R.index = -(k₀ : ℤ) := by
  rw [R.index_of_injective h.injective_rightShift, h.range_rightShift]
  have hfin : Module.finrank 𝕜 (X ⧸ (b.proj k₀).ker) = k₀ := by
    rw [LinearEquiv.finrank_eq (b.proj k₀).toLinearMap.quotKerEquivRange]
    exact b.finrank_range_proj k₀
  rw [hfin]

end IsShiftPair

end ShiftPair

section ShiftPairFredholm

namespace IsShiftPair

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  {b : SchauderBasis 𝕜 X} {k₀ : ℕ} {R L : X →L[𝕜] X}

/-- On a Banach space over `ℝ` or `ℂ`, the left shift `L` is Fredholm. -/
theorem isFredholm_leftShift (h : IsShiftPair b k₀ R L) :
    L.IsFredholm := by
  have hker : FiniteDimensional 𝕜 L.ker := h.finiteDimensional_ker_leftShift
  have hcoker : FiniteDimensional 𝕜 (X ⧸ L.range) := by
    rw [LinearMap.range_eq_top.2 h.surjective_leftShift]
    infer_instance
  exact ContinuousLinearMap.IsFredholm.of_finite_ker_coker L hker hcoker

/-- On a Banach space over `ℝ` or `ℂ`, the right shift `R` is Fredholm. -/
theorem isFredholm_rightShift (h : IsShiftPair b k₀ R L) :
    R.IsFredholm := by
  have hker : FiniteDimensional 𝕜 R.ker := by
    rw [LinearMap.ker_eq_bot.2 h.injective_rightShift]
    infer_instance
  have hcoker : FiniteDimensional 𝕜 (X ⧸ R.range) := by
    rw [h.range_rightShift]
    have hfin_rng : FiniteDimensional 𝕜 (b.proj k₀).toLinearMap.range := by
      rw [b.range_proj_eq_span]
      exact FiniteDimensional.span_of_finite 𝕜 ((Finset.range k₀).finite_toSet.image b)
    exact Module.Finite.equiv (b.proj k₀).toLinearMap.quotKerEquivRange.symm
  exact ContinuousLinearMap.IsFredholm.of_finite_ker_coker R hker hcoker

end IsShiftPair

end ShiftPairFredholm

section FerencziLemma

/-- A classical `b : SchauderBasis 𝕜 X` satisfies a **lower `log₂(t + 1)`-estimate** if for every
`n : ℕ`, every strictly increasing block-boundary sequence `m : ℕ → ℕ`, and every sequence of
consecutive block vectors `x : ℕ → X` with `x k ∈ span 𝕜 (b '' Finset.Ico (m k) (m (k + 1)))` for
all `k < n`, one has
`∑ k ∈ Finset.range n, ‖x k‖ ≤ Real.logb 2 (n + 1) * ‖∑ k ∈ Finset.range n, x k‖`. -/
def HasLowerLogTwoEstimate {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (b : SchauderBasis 𝕜 X) : Prop :=
  ∀ (n : ℕ) (m : ℕ → ℕ), StrictMono m →
    ∀ x : ℕ → X,
      (∀ k < n, x k ∈ Submodule.span 𝕜 (b '' (Finset.Ico (m k) (m (k + 1)) : Set ℕ))) →
      ∑ k ∈ Finset.range n, ‖x k‖ ≤ Real.logb 2 ((n : ℝ) + 1) * ‖∑ k ∈ Finset.range n, x k‖

/-- Defining formula for `PaperLib.Analysis.Normed.HasLowerLogTwoEstimate`. -/
theorem hasLowerLogTwoEstimate_def {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (b : SchauderBasis 𝕜 X) :
    HasLowerLogTwoEstimate b =
      ∀ (n : ℕ) (m : ℕ → ℕ), StrictMono m →
        ∀ x : ℕ → X,
          (∀ k < n, x k ∈ Submodule.span 𝕜 (b '' (Finset.Ico (m k) (m (k + 1)) : Set ℕ))) →
          ∑ k ∈ Finset.range n, ‖x k‖ ≤
            Real.logb 2 ((n : ℝ) + 1) * ‖∑ k ∈ Finset.range n, x k‖ :=
  (rfl)

/-- Coordinate-shift identity for a `k₀`-fold left shift `L` on a classical `SchauderBasis`:
`b.coord i (L x) = b.coord (i + k₀) x` for all `i : ℕ` and `x : X`. -/
theorem coord_leftShift_apply {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (b : SchauderBasis 𝕜 X) {k₀ : ℕ} {L : X →L[𝕜] X}
    (hL_lt : ∀ j < k₀, L (b j) = 0) (hL_add : ∀ n, L (b (n + k₀)) = b n) (i : ℕ) (x : X) :
    b.coord i (L x) = b.coord (i + k₀) x := by
  have heq : (b.coord i).comp L = b.coord (i + k₀) := by
    refine ContinuousLinearMap.ext_on b.dense_span fun y hy ↦ ?_
    rcases hy with ⟨m, rfl⟩
    change b.coord i (L (b m)) = b.coord (i + k₀) (b m)
    by_cases hm : m < k₀
    · have hne : i + k₀ ≠ m := by omega
      simp [hL_lt m hm, b.ortho, hne]
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hm)
      have hcomm : k₀ + n = n + k₀ := Nat.add_comm k₀ n
      rw [hcomm, hL_add n]
      by_cases hin : i = n <;> simp [b.ortho, hin]
  exact DFunLike.congr_fun heq x

/-- For a normalized `SchauderBasis`, the coordinate sequence `n ↦ b.coord n x` tends to `0`. -/
theorem tendsto_coord_zero_of_isNormalized {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {b : SchauderBasis 𝕜 X}
    (hnorm : b.IsNormalized) (x : X) :
    Tendsto (fun n ↦ b.coord n x) atTop (𝓝 0) := by
  rw [GeneralSchauderBasis.isNormalized_iff] at hnorm
  have hproj : Tendsto (fun n ↦ b.proj (n + 1) x - b.proj n x) atTop (𝓝 (x - x)) :=
    (b.tendsto_proj x |>.comp (tendsto_add_atTop_nat 1)).sub (b.tendsto_proj x)
  rw [sub_self] at hproj
  have hterm : (fun n ↦ b.proj (n + 1) x - b.proj n x) = fun n ↦ b.coord n x • b n := by
    ext n
    rw [b.proj_apply, b.proj_apply, Finset.sum_range_succ, add_sub_cancel_left]
  rw [hterm] at hproj
  have hnorm_tend : Tendsto (fun n ↦ ‖b.coord n x • b n‖) atTop (𝓝 0) := by
    simpa using hproj.norm
  have hnorm_eq : (fun n ↦ ‖b.coord n x • b n‖) = fun n ↦ ‖b.coord n x‖ := by
    ext n
    rw [norm_smul, hnorm n, mul_one]
  rw [hnorm_eq] at hnorm_tend
  exact tendsto_zero_iff_norm_tendsto_zero.2 hnorm_tend

/-- **Ferenczi's Lemma (Part 1: Injectivity)**: for `1 ≤ k₀`, if `b : SchauderBasis 𝕜 X` is
normalized and `L : X →L[𝕜] X` satisfies `L (b j) = 0` for `j < k₀` and `L (b (n + k₀)) = b n`,
then `id - L` is injective. -/
theorem injective_id_sub_leftShift {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {b : SchauderBasis 𝕜 X} (hnorm : b.IsNormalized)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) {L : X →L[𝕜] X}
    (hL_lt : ∀ j < k₀, L (b j) = 0) (hL_add : ∀ n, L (b (n + k₀)) = b n) :
    Function.Injective (ContinuousLinearMap.id 𝕜 X - L) := by
  intro x₁ x₂ hx₁₂
  rw [← sub_eq_zero]
  set x := x₁ - x₂
  have hx : (ContinuousLinearMap.id 𝕜 X - L) x = 0 := by rw [map_sub, hx₁₂, sub_self]
  have hLx : L x = x := by
    have hsub : x - L x = 0 := hx
    exact (sub_eq_zero.1 hsub).symm
  have hper : ∀ i m : ℕ, b.coord i x = b.coord (i + m * k₀) x := by
    intro i m
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep := coord_leftShift_apply b hL_lt hL_add (i + m * k₀) x
      rw [hLx, show i + m * k₀ + k₀ = i + (m + 1) * k₀ by ring] at hstep
      exact ih.trans hstep
  have hcoord0 : ∀ i : ℕ, b.coord i x = 0 := by
    intro i
    have hsm : StrictMono (fun m : ℕ ↦ i + m * k₀) := fun m₁ m₂ hm ↦ by
      nlinarith
    have hlim : Tendsto (fun m : ℕ ↦ b.coord (i + m * k₀) x) atTop (𝓝 0) :=
      (tendsto_coord_zero_of_isNormalized hnorm x).comp hsm.tendsto_atTop
    have hconst : Tendsto (fun _ : ℕ ↦ b.coord i x) atTop (𝓝 0) :=
      hlim.congr fun m ↦ (hper i m).symm
    exact tendsto_nhds_unique tendsto_const_nhds hconst
  have hproj0 : ∀ n : ℕ, b.proj n x = 0 := fun n ↦ by
    simp [b.proj_apply, hcoord0]
  have hzero_lim : Tendsto (fun n : ℕ ↦ b.proj n x) atTop (𝓝 0) := by
    simp_rw [hproj0]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique (b.tendsto_proj x) hzero_lim

/-- **Ferenczi's Lemma (Part 2: Failure of Lower Bound)**: for `1 ≤ k₀`, if `b : SchauderBasis 𝕜 X`
is normalized, satisfies `HasLowerLogTwoEstimate b`, and `L : X →L[𝕜] X` satisfies `L (b j) = 0` for
`j < k₀` and `L (b (n + k₀)) = b n`, then `id - L` is not bounded below. -/
theorem not_bounded_below_id_sub_leftShift {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {b : SchauderBasis 𝕜 X} (hnorm : b.IsNormalized)
    (hlog : HasLowerLogTwoEstimate b) {k₀ : ℕ} (hk₀ : 1 ≤ k₀) {L : X →L[𝕜] X}
    (hL_lt : ∀ j < k₀, L (b j) = 0) (hL_add : ∀ n, L (b (n + k₀)) = b n) :
    ¬ ∃ ε : ℝ, 0 < ε ∧ ∀ x : X, ε * ‖x‖ ≤ ‖(ContinuousLinearMap.id 𝕜 X - L) x‖ := by
  have hnorm_fn : ∀ i, ‖b i‖ = 1 := GeneralSchauderBasis.isNormalized_iff.1 hnorm
  rintro ⟨ε, hε, hbound⟩
  let w : ℕ → X := fun n ↦ ∑ j ∈ Finset.range n, b j
  have hw_low : ∀ n : ℕ, (n : ℝ) ≤ Real.logb 2 ((n : ℝ) + 1) * ‖w n‖ := fun n ↦ by
    have h1 := hlog n id strictMono_id b fun k _ ↦
      Submodule.subset_span ⟨k, by simp, rfl⟩
    have hsum : ∑ k ∈ Finset.range n, ‖b k‖ = (n : ℝ) := by
      rw [Finset.sum_congr rfl fun k _ ↦ hnorm_fn k, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one]
    rwa [hsum] at h1
  have hw_diff : ∀ n : ℕ, k₀ ≤ n →
      ‖(ContinuousLinearMap.id 𝕜 X - L) (w n)‖ ≤ (k₀ : ℝ) := fun n hn ↦ by
    have hLw : L (w n) = w (n - k₀) := by
      dsimp [w]
      rw [map_sum]
      have hsplit : Finset.range n = Finset.range k₀ ∪ Finset.Ico k₀ n := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_union (Finset.disjoint_left.2 fun j hj1 hj2 ↦ by
        simp only [Finset.mem_range] at hj1; simp only [Finset.mem_Ico] at hj2; omega)]
      have hzero : ∑ j ∈ Finset.range k₀, L (b j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ hL_lt j (Finset.mem_range.1 hj)
      rw [hzero, zero_add]
      refine Finset.sum_bij (fun j _ ↦ j - k₀)
        (fun j hj ↦ by simp only [Finset.mem_Ico] at hj; simp; omega)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_Ico] at hj₁ hj₂; omega)
        (fun i hi ↦ ⟨i + k₀, by simp only [Finset.mem_range] at hi; simp; omega, by omega⟩)
        (fun j hj ↦ ?_)
      simp only [Finset.mem_Ico] at hj
      conv_lhs => rw [show j = (j - k₀) + k₀ by omega]
      exact hL_add (j - k₀)
    have hsub : (ContinuousLinearMap.id 𝕜 X - L) (w n) = ∑ j ∈ Finset.Ico (n - k₀) n, b j := by
      simp only [sub_apply, ContinuousLinearMap.id_apply, hLw, w]
      have hunion : Finset.range (n - k₀) ∪ Finset.Ico (n - k₀) n = Finset.range n := by
        ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (n - k₀)) (Finset.Ico (n - k₀) n) :=
        Finset.disjoint_left.2 fun j hj1 hj2 ↦ by
          simp only [Finset.mem_range] at hj1; simp only [Finset.mem_Ico] at hj2; omega
      rw [← hunion, Finset.sum_union hdisj, add_sub_cancel_left]
    rw [hsub]
    calc ‖∑ j ∈ Finset.Ico (n - k₀) n, b j‖
        ≤ ∑ j ∈ Finset.Ico (n - k₀) n, ‖b j‖ := norm_sum_le _ _
      _ = ∑ _j ∈ Finset.Ico (n - k₀) n, (1 : ℝ) := Finset.sum_congr rfl fun j _ ↦ hnorm_fn j
      _ = ((Finset.Ico (n - k₀) n).card : ℝ) := by simp
      _ = (k₀ : ℝ) := by rw [Nat.card_Ico]; norm_cast; omega
  have hlim_real : Tendsto (fun x : ℝ ↦ (k₀ : ℝ) * (Real.logb 2 x ^ 1 / (1 * x + (-1))))
      atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 (-1) 1 one_ne_zero).const_mul
      (k₀ : ℝ)
  have hshift_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  have hlim_nat : Tendsto (fun n : ℕ ↦ (k₀ : ℝ) * (Real.logb 2 ((n : ℝ) + 1) / (n : ℝ)))
      atTop (𝓝 0) := by
    refine (hlim_real.comp hshift_atTop).congr fun n ↦ ?_
    dsimp [Function.comp_def]
    ring
  have hev : ∀ᶠ n : ℕ in atTop, (k₀ : ℝ) * (Real.logb 2 ((n : ℝ) + 1) / (n : ℝ)) < ε :=
    (tendsto_order.1 hlim_nat).2 ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  let m : ℕ := max N (max k₀ 2)
  have hm_N : N ≤ m := le_max_left _ _
  have hm_k₀ : k₀ ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hm_two : 2 ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlog_pos : 0 < Real.logb 2 ((m : ℝ) + 1) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < m + 1))
  have h1 : ε * (m : ℝ) ≤ ε * (Real.logb 2 ((m : ℝ) + 1) * ‖w m‖) :=
    mul_le_mul_of_nonneg_left (hw_low m) hε.le
  have h2 : ε * ‖w m‖ ≤ (k₀ : ℝ) := (hbound (w m)).trans (hw_diff m hm_k₀)
  have h3 : ε * (m : ℝ) ≤ (k₀ : ℝ) * Real.logb 2 ((m : ℝ) + 1) := by
    calc ε * (m : ℝ) ≤ Real.logb 2 ((m : ℝ) + 1) * (ε * ‖w m‖) := by linarith
      _ ≤ Real.logb 2 ((m : ℝ) + 1) * (k₀ : ℝ) :=
          mul_le_mul_of_nonneg_left h2 hlog_pos.le
      _ = (k₀ : ℝ) * Real.logb 2 ((m : ℝ) + 1) := mul_comm _ _
  have h4 : ε ≤ (k₀ : ℝ) * (Real.logb 2 ((m : ℝ) + 1) / (m : ℝ)) := by
    rw [← mul_div_assoc, le_div_iff₀ hm_pos]
    exact h3
  linarith [hN m hm_N]

/-- **Ferenczi's Lemma (Part 3: Non-Closed Range)**: on a Banach space `X` over a complete
nontrivially normed field `𝕜`, under the hypotheses of Ferenczi's lemma (`1 ≤ k₀`), the range of
`id - L` is not closed in `X`. -/
theorem not_isClosed_range_id_sub_leftShift {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {b : SchauderBasis 𝕜 X} (hnorm : b.IsNormalized) (hlog : HasLowerLogTwoEstimate b)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) {L : X →L[𝕜] X}
    (hL_lt : ∀ j < k₀, L (b j) = 0) (hL_add : ∀ n, L (b (n + k₀)) = b n) :
    ¬ IsClosed (Set.range (ContinuousLinearMap.id 𝕜 X - L)) := by
  have hnorm_fn : ∀ i, ‖b i‖ = 1 := GeneralSchauderBasis.isNormalized_iff.1 hnorm
  have hinj := injective_id_sub_leftShift hnorm hk₀ hL_lt hL_add
  rw [(ContinuousLinearMap.id 𝕜 X - L).isClosed_range_iff_antilipschitz_of_injective hinj]
  rintro ⟨K, hK⟩
  have hbound : ∀ x : X, ‖x‖ ≤ (K : ℝ) * ‖(ContinuousLinearMap.id 𝕜 X - L) x‖ := fun x ↦ by
    have hd := hK.le_mul_dist x 0
    simpa [dist_zero_right, map_zero] using hd
  have hK_pos : (0 : ℝ) < (K : ℝ) := by
    have hle := hbound (b 0)
    rw [hnorm_fn 0] at hle
    by_contra hle0
    have hK0 : (K : ℝ) = 0 := le_antisymm (not_lt.1 hle0) K.coe_nonneg
    rw [hK0, zero_mul] at hle
    linarith
  refine not_bounded_below_id_sub_leftShift hnorm hlog hk₀ hL_lt hL_add
    ⟨(K : ℝ)⁻¹, inv_pos.2 hK_pos, fun x ↦ ?_⟩
  rw [inv_mul_le_iff₀ hK_pos]
  exact hbound x

/-- **Ferenczi's Lemma** (V. Ferenczi, *Uniqueness of complex structure and real hereditarily
indecomposable Banach spaces*, Adv. Math. **213** (2007), 415--437): for every Banach space `X`
over `[RCLike 𝕜]` with a normalized `b : SchauderBasis 𝕜 X` satisfying
`HasLowerLogTwoEstimate b` and a bounded `k₀`-fold left shift `L : X →L[𝕜] X` (`1 ≤ k₀`), the
operator `id - L` is injective, not bounded below, and its range is not closed in `X`. -/
theorem ferenczi_id_sub_leftShift {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {b : SchauderBasis 𝕜 X} (hnorm : b.IsNormalized) (hlog : HasLowerLogTwoEstimate b)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) {L : X →L[𝕜] X}
    (hL_lt : ∀ j < k₀, L (b j) = 0) (hL_add : ∀ n, L (b (n + k₀)) = b n) :
    Function.Injective (ContinuousLinearMap.id 𝕜 X - L) ∧
      (¬ ∃ ε : ℝ, 0 < ε ∧ ∀ x : X, ε * ‖x‖ ≤ ‖(ContinuousLinearMap.id 𝕜 X - L) x‖) ∧
      ¬ IsClosed (Set.range (ContinuousLinearMap.id 𝕜 X - L)) :=
  ⟨injective_id_sub_leftShift hnorm hk₀ hL_lt hL_add,
    not_bounded_below_id_sub_leftShift hnorm hlog hk₀ hL_lt hL_add,
    not_isClosed_range_id_sub_leftShift hnorm hlog hk₀ hL_lt hL_add⟩

end FerencziLemma

/-! ### Section 3: Fredholm Index Zero on Banach Spaces Not Isomorphic to Proper Subspaces -/

private theorem ProperSubspaceObstruction
    {𝕜 X₁ X₀ Y₁ Y₀ X : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [AddCommGroup X₁] [Module 𝕜 X₁] [TopologicalSpace X₁]
    [AddCommGroup X₀] [Module 𝕜 X₀] [TopologicalSpace X₀] [IsTopologicalAddGroup X₀]
    [ContinuousSMul 𝕜 X₀] [T2Space X₀] [FiniteDimensional 𝕜 X₀]
    [AddCommGroup Y₁] [Module 𝕜 Y₁] [TopologicalSpace Y₁]
    [AddCommGroup Y₀] [Module 𝕜 Y₀] [TopologicalSpace Y₀] [IsTopologicalAddGroup Y₀]
    [ContinuousSMul 𝕜 Y₀] [T2Space Y₀] [FiniteDimensional 𝕜 Y₀]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
    (hproper : ∀ W : Submodule 𝕜 X, IsClosed (W : Set X) → W ≠ ⊤ → IsEmpty (W ≃L[𝕜] X))
    (eX : (X₁ × X₀) ≃L[𝕜] X) (eY : (Y₁ × Y₀) ≃L[𝕜] X) (e1 : X₁ ≃L[𝕜] Y₁)
    (hlt : Module.finrank 𝕜 X₀ < Module.finrank 𝕜 Y₀) :
    False := by
  let bX := Module.finBasis 𝕜 X₀
  let bY := Module.finBasis 𝕜 Y₀
  let emb0 : X₀ →ₗ[𝕜] Y₀ :=
    bX.constr 𝕜 fun i ↦ bY ⟨i.1, Nat.lt_trans i.2 hlt⟩
  have hemb0_inj : Function.Injective emb0 := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, ← bX.sum_repr v, map_sum] at hv
    have hsum : ∑ i, (bX.repr v i) • bY ⟨i.1, Nat.lt_trans i.2 hlt⟩ = 0 := by
      simpa [emb0] using hv
    have hli := bY.linearIndependent.comp
      (fun i : Fin (Module.finrank 𝕜 X₀) ↦ (⟨i.1, Nat.lt_trans i.2 hlt⟩ :
        Fin (Module.finrank 𝕜 Y₀)))
      (fun i j hij ↦ Fin.ext (Fin.mk.inj hij))
    have h0 := linearIndependent_iff'.1 hli Finset.univ (bX.repr v) hsum
    have hrepr0 : bX.repr v = 0 := by ext i; exact h0 i (Finset.mem_univ i)
    rw [Submodule.mem_bot]
    exact bX.repr.injective (hrepr0.trans (map_zero _).symm)
  have hR_closed : IsClosed (emb0.range : Set Y₀) := emb0.range.isClosed_of_finiteDimensional
  have hR_ne_top : emb0.range ≠ ⊤ := by
    intro htop
    have hfr := LinearMap.finrank_range_of_inj hemb0_inj
    rw [htop, finrank_top] at hfr
    omega
  let e0 : X₀ ≃L[𝕜] emb0.range :=
    (LinearEquiv.ofInjective emb0 hemb0_inj).toContinuousLinearEquiv
  let S : Submodule 𝕜 (Y₁ × Y₀) := (⊤ : Submodule 𝕜 Y₁).prod emb0.range
  have hS_closed : IsClosed (S : Set (Y₁ × Y₀)) := isClosed_univ.prod hR_closed
  let W : Submodule 𝕜 X := S.map eY.toLinearMap
  have hW_closed : IsClosed (W : Set X) := by
    have himg : (W : Set X) = eY '' (S : Set (Y₁ × Y₀)) := Submodule.map_coe eY.toLinearMap S
    rw [himg]
    exact eY.toHomeomorph.isClosed_image.2 hS_closed
  have hW_ne_top : W ≠ ⊤ := by
    intro htop
    obtain ⟨y0, hy0⟩ : ∃ y0 : Y₀, y0 ∉ emb0.range := by
      by_contra hall; push Not at hall
      exact hR_ne_top (eq_top_iff.2 fun y _ ↦ hall y)
    have hmem : eY (0, y0) ∈ W := by rw [htop]; trivial
    rw [Submodule.mem_map] at hmem
    obtain ⟨p, hpS, hp_eq⟩ := hmem
    have hp0 : p = (0, y0) := eY.injective hp_eq
    rw [hp0] at hpS
    exact hy0 hpS.2
  let eS : (X₁ × X₀) ≃L[𝕜] S :=
    { toFun := fun q ↦ ⟨(e1 q.1, (e0 q.2 : Y₀)), ⟨trivial, (e0 q.2).2⟩⟩
      invFun := fun s ↦ (e1.symm s.1.1, e0.symm ⟨s.1.2, s.2.2⟩)
      left_inv := fun ⟨q1, q2⟩ ↦ by simp
      right_inv := fun ⟨⟨s1, s2⟩, hs⟩ ↦ by apply Subtype.ext; simp
      map_add' := fun q1 q2 ↦ by apply Subtype.ext; simp
      map_smul' := fun c q ↦ by apply Subtype.ext; simp
      continuous_toFun :=
        ((e1.continuous.comp continuous_fst).prodMk
          (continuous_subtype_val.comp (e0.continuous.comp continuous_snd))).subtype_mk _
      continuous_invFun :=
        (e1.symm.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          (e0.symm.continuous.comp (Continuous.subtype_mk
            (continuous_snd.comp continuous_subtype_val) fun s ↦ s.2.2)) }
  let eSW : S ≃L[𝕜] W := eY.submoduleMap S
  exact (hproper W hW_closed hW_ne_top).false (eSW.symm.trans (eS.symm.trans eX))

/-- On a Hausdorff topological vector space `X` over a complete nontrivially normed field `𝕜` that
is not topologically linearly equivalent to any proper closed submodule `W < ⊤`, every Fredholm
endomorphism `T : X →L[𝕜] X` has Fredholm index `0`. -/
theorem isFredholm_index_eq_zero_of_forall_proper_subspace_isEmpty_equiv
    {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [T2Space X]
    (hproper : ∀ W : Submodule 𝕜 X, IsClosed (W : Set X) → W ≠ ⊤ → IsEmpty (W ≃L[𝕜] X))
    {T : X →L[𝕜] X} (hT : T.IsFredholm) :
    T.index = 0 := by
  obtain ⟨pkg⟩ := hT.nonempty_fredholmPackage
  have : FiniteDimensional 𝕜 pkg.decDom.X₀ := pkg.decDom.finite_X₀
  have : FiniteDimensional 𝕜 pkg.decCodom.X₀ := pkg.decCodom.finite_X₀
  have hidx : T.index = (Module.finrank 𝕜 pkg.decDom.X₀ : ℤ) -
      (Module.finrank 𝕜 pkg.decCodom.X₀ : ℤ) := by
    rw [T.index_eq_finrank_sub, pkg.ker_eq, pkg.range_eq,
      LinearEquiv.finrank_eq
        (Submodule.quotientEquivOfIsCompl pkg.decCodom.X₁ pkg.decCodom.X₀
          pkg.decCodom.isTopCompl.isCompl)]
  by_contra hne
  have hne_nat : Module.finrank 𝕜 pkg.decDom.X₀ ≠ Module.finrank 𝕜 pkg.decCodom.X₀ := by
    intro heq; apply hne; rw [hidx, heq, sub_self]
  let eDom : (pkg.decDom.X₁ × pkg.decDom.X₀) ≃L[𝕜] X :=
    pkg.decDom.X₁.prodEquivOfIsTopCompl pkg.decDom.X₀ pkg.decDom.isTopCompl
  let eCodom : (pkg.decCodom.X₁ × pkg.decCodom.X₀) ≃L[𝕜] X :=
    pkg.decCodom.X₁.prodEquivOfIsTopCompl pkg.decCodom.X₀ pkg.decCodom.isTopCompl
  rcases lt_or_gt_of_ne hne_nat with hlt | hgt
  · exact ProperSubspaceObstruction hproper eDom eCodom pkg.equiv hlt
  · exact ProperSubspaceObstruction hproper eCodom eDom pkg.equiv.symm hgt

/-! ### Section 4: Gowers--Maurey Shift Spaces and Gowers' Hyperplane Statement -/

section ExoticStatements

universe u

/-- A normed space `X` over `𝕜` is a **`k₀`-fold Gowers--Maurey shift space** (W. T. Gowers and
B. Maurey, *Banach spaces with small spaces of operators*, Math. Ann. **307** (1997), 543--568)
if:
1. `X` admits a normalized `b : SchauderBasis 𝕜 X`, an isometric `k₀`-fold right shift `R`
   (`∀ x, ‖R x‖ = ‖x‖`), and a bounded `k₀`-fold left shift `L` forming `IsShiftPair b k₀ R L`,
   with `b` satisfying `HasLowerLogTwoEstimate b`;
2. `X` is indecomposable (`IsIndecomposable 𝕜 X`);
3. the set `{T.index | T : X →L[𝕜] X, T.IsFredholm}` of Fredholm indices on `X` equals
   `{m : ℤ | (k₀ : ℤ) ∣ m}`, `X` is not isomorphic to any closed infinite-codimensional subspace
   `W`, and a closed subspace `W ≤ X` satisfies `Nonempty (W ≃L[𝕜] X)` if and only if
   `FiniteDimensional 𝕜 (X ⧸ W) ∧ k₀ ∣ Module.finrank 𝕜 (X ⧸ W)`;
4. `X` contains no closed infinite-dimensional subspace admitting an `ℕ`-indexed unconditional
   Schauder basis (i.e., `X` contains no unconditional basic sequences). -/
def IsGowersMaureyShiftSpace (𝕜 : Type*) [RCLike 𝕜] (k₀ : ℕ) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  (∃ (b : SchauderBasis 𝕜 X) (R L : X →L[𝕜] X),
      b.IsNormalized ∧ (∀ x : X, ‖R x‖ = ‖x‖) ∧
        IsShiftPair b k₀ R L ∧ HasLowerLogTwoEstimate b) ∧
    IsIndecomposable 𝕜 X ∧
    ({m : ℤ | ∃ T : X →L[𝕜] X, T.IsFredholm ∧ T.index = m} = {m : ℤ | (k₀ : ℤ) ∣ m}) ∧
    (∀ W : Submodule 𝕜 X, IsClosed (W : Set X) →
      (Nonempty (W ≃L[𝕜] X) ↔ FiniteDimensional 𝕜 (X ⧸ W) ∧ k₀ ∣ Module.finrank 𝕜 (X ⧸ W))) ∧
    (∀ M : Submodule 𝕜 X, IsClosed (M : Set X) → ¬ FiniteDimensional 𝕜 M →
      IsEmpty (UnconditionalSchauderBasis ℕ 𝕜 M))

/-- Defining formula for `PaperLib.Analysis.Normed.IsGowersMaureyShiftSpace`. -/
theorem isGowersMaureyShiftSpace_def (𝕜 : Type*) [RCLike 𝕜] (k₀ : ℕ) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    IsGowersMaureyShiftSpace 𝕜 k₀ X =
      ((∃ (b : SchauderBasis 𝕜 X) (R L : X →L[𝕜] X),
          b.IsNormalized ∧ (∀ x : X, ‖R x‖ = ‖x‖) ∧
            IsShiftPair b k₀ R L ∧ HasLowerLogTwoEstimate b) ∧
        IsIndecomposable 𝕜 X ∧
        ({m : ℤ | ∃ T : X →L[𝕜] X, T.IsFredholm ∧ T.index = m} = {m : ℤ | (k₀ : ℤ) ∣ m}) ∧
        (∀ W : Submodule 𝕜 X, IsClosed (W : Set X) →
          (Nonempty (W ≃L[𝕜] X) ↔ FiniteDimensional 𝕜 (X ⧸ W) ∧ k₀ ∣ Module.finrank 𝕜 (X ⧸ W))) ∧
        (∀ M : Submodule 𝕜 X, IsClosed (M : Set X) → ¬ FiniteDimensional 𝕜 M →
          IsEmpty (UnconditionalSchauderBasis ℕ 𝕜 M))) :=
  (rfl)

/-- Equivalence characterization of `PaperLib.Analysis.Normed.IsGowersMaureyShiftSpace`. -/
theorem isGowersMaureyShiftSpace_iff (𝕜 : Type*) [RCLike 𝕜] (k₀ : ℕ) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    IsGowersMaureyShiftSpace 𝕜 k₀ X ↔
      (∃ (b : SchauderBasis 𝕜 X) (R L : X →L[𝕜] X),
          b.IsNormalized ∧ (∀ x : X, ‖R x‖ = ‖x‖) ∧
            IsShiftPair b k₀ R L ∧ HasLowerLogTwoEstimate b) ∧
        IsIndecomposable 𝕜 X ∧
        ({m : ℤ | ∃ T : X →L[𝕜] X, T.IsFredholm ∧ T.index = m} = {m : ℤ | (k₀ : ℤ) ∣ m}) ∧
        (∀ W : Submodule 𝕜 X, IsClosed (W : Set X) →
          (Nonempty (W ≃L[𝕜] X) ↔ FiniteDimensional 𝕜 (X ⧸ W) ∧ k₀ ∣ Module.finrank 𝕜 (X ⧸ W))) ∧
        (∀ M : Submodule 𝕜 X, IsClosed (M : Set X) → ¬ FiniteDimensional 𝕜 M →
          IsEmpty (UnconditionalSchauderBasis ℕ 𝕜 M)) :=
  Iff.rfl

/-- Every `k₀`-fold Gowers--Maurey shift space is infinite-dimensional, since it admits an
`ℕ`-indexed Schauder basis of linearly independent vectors. -/
theorem IsGowersMaureyShiftSpace.not_finiteDimensional {𝕜 : Type*} [RCLike 𝕜] {k₀ : ℕ}
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (hX : IsGowersMaureyShiftSpace 𝕜 k₀ X) :
    ¬ FiniteDimensional 𝕜 X := by
  rcases hX.1 with ⟨b, _, _, _, _, _, _⟩
  exact fun _ ↦ Module.Finite.not_linearIndependent_of_infinite _ b.linearIndependent

/-- Every `k₀`-fold Gowers--Maurey shift space is not isomorphic to any closed subspace of
infinite codimension. -/
theorem IsGowersMaureyShiftSpace.isEmpty_equiv_of_not_finiteDimensional_quotient
    {𝕜 : Type*} [RCLike 𝕜] {k₀ : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (hX : IsGowersMaureyShiftSpace 𝕜 k₀ X) {W : Submodule 𝕜 X} (hW : IsClosed (W : Set X))
    (hinf : ¬ FiniteDimensional 𝕜 (X ⧸ W)) :
    IsEmpty (W ≃L[𝕜] X) :=
  ⟨fun e ↦ hinf ((hX.2.2.2.1 W hW).1 ⟨e⟩).1⟩

/-- Under standard Lean axioms, consequence on any complete `k₀`-fold Gowers--Maurey shift space
for `1 ≤ k₀`: the left shift `L` is Fredholm of index `(k₀ : ℤ)`, while `id - L` is injective,
not bounded below, and has non-closed range in `X`. -/
theorem IsGowersMaureyShiftSpace.exists_leftShift_isFredholm_and_ferenczi
    {𝕜 : Type*} [RCLike 𝕜] {k₀ : ℕ} (hk₀ : 1 ≤ k₀) {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (hX : IsGowersMaureyShiftSpace 𝕜 k₀ X) :
    ∃ L : X →L[𝕜] X, L.IsFredholm ∧ L.index = (k₀ : ℤ) ∧
      Function.Injective (ContinuousLinearMap.id 𝕜 X - L) ∧
      (¬ ∃ ε : ℝ, 0 < ε ∧ ∀ x : X, ε * ‖x‖ ≤ ‖(ContinuousLinearMap.id 𝕜 X - L) x‖) ∧
      ¬ IsClosed (Set.range (ContinuousLinearMap.id 𝕜 X - L)) := by
  rcases hX.1 with ⟨b, _, L, hnorm, _, hshift, hlog⟩
  exact ⟨L, hshift.isFredholm_leftShift, hshift.index_leftShift,
    ferenczi_id_sub_leftShift hnorm hlog hk₀ (fun _ hj ↦ hshift.map_leftShift_lt hj)
      hshift.map_leftShift_add⟩

/-- **Gowers--Maurey Shift-Space Theorem** (W. T. Gowers and B. Maurey, *Math. Ann.* **307**
(1997), 543--568): for every `k₀ : ℕ`, there exists a Banach space `X` over `𝕜` satisfying
`IsGowersMaureyShiftSpace 𝕜 k₀ X`. -/
def GowersMaureyShiftStatement (𝕜 : Type u) [RCLike 𝕜] : Prop :=
  ∀ k₀ : ℕ, ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace 𝕜 X) (_ : CompleteSpace X),
    IsGowersMaureyShiftSpace 𝕜 k₀ X

/-- Defining formula for `PaperLib.Analysis.Normed.GowersMaureyShiftStatement`. -/
theorem gowersMaureyShiftStatement_def (𝕜 : Type u) [RCLike 𝕜] :
    GowersMaureyShiftStatement 𝕜 =
      ∀ k₀ : ℕ, ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace 𝕜 X)
        (_ : CompleteSpace X), IsGowersMaureyShiftSpace 𝕜 k₀ X :=
  (rfl)

/-- Equivalence characterization of `PaperLib.Analysis.Normed.GowersMaureyShiftStatement`. -/
theorem gowersMaureyShiftStatement_iff (𝕜 : Type u) [RCLike 𝕜] :
    GowersMaureyShiftStatement 𝕜 ↔
      ∀ k₀ : ℕ, ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace 𝕜 X)
        (_ : CompleteSpace X), IsGowersMaureyShiftSpace 𝕜 k₀ X :=
  Iff.rfl

/-- **Gowers' Solution to Banach's Hyperplane Problem** (W. T. Gowers, *A new dichotomy for Banach
spaces*, Geom. Funct. Anal. **4** (1994), 249--269; see also Gowers--Maurey 1997, Section (5.1)):
there exists an infinite-dimensional Banach space `Z` over `𝕜` admitting an `ℕ`-indexed
unconditional Schauder basis such that `Z` is not topologically linearly isomorphic to any proper
closed subspace `W < ⊤` of itself. (Reflexivity of any such space `Z` is deduced unconditionally
from Sobczyk's theorem, Finol--Wójtowicz `ℓ¹`-complementation, and James's unconditional-basis
reflexivity theorem.) -/
def GowersHyperplaneStatement (𝕜 : Type u) [RCLike 𝕜] : Prop :=
  ∃ (Z : Type u) (_ : NormedAddCommGroup Z) (_ : NormedSpace 𝕜 Z) (_ : CompleteSpace Z),
    ¬ FiniteDimensional 𝕜 Z ∧
      Nonempty (UnconditionalSchauderBasis ℕ 𝕜 Z) ∧
      ∀ W : Submodule 𝕜 Z, IsClosed (W : Set Z) → W ≠ ⊤ → IsEmpty (W ≃L[𝕜] Z)

/-- Defining formula for `PaperLib.Analysis.Normed.GowersHyperplaneStatement`. -/
theorem gowersHyperplaneStatement_def (𝕜 : Type u) [RCLike 𝕜] :
    GowersHyperplaneStatement 𝕜 =
      ∃ (Z : Type u) (_ : NormedAddCommGroup Z) (_ : NormedSpace 𝕜 Z) (_ : CompleteSpace Z),
        ¬ FiniteDimensional 𝕜 Z ∧
          Nonempty (UnconditionalSchauderBasis ℕ 𝕜 Z) ∧
          ∀ W : Submodule 𝕜 Z, IsClosed (W : Set Z) → W ≠ ⊤ → IsEmpty (W ≃L[𝕜] Z) :=
  (rfl)

/-- Equivalence characterization of `PaperLib.Analysis.Normed.GowersHyperplaneStatement`. -/
theorem gowersHyperplaneStatement_iff (𝕜 : Type u) [RCLike 𝕜] :
    GowersHyperplaneStatement 𝕜 ↔
      ∃ (Z : Type u) (_ : NormedAddCommGroup Z) (_ : NormedSpace 𝕜 Z) (_ : CompleteSpace Z),
        ¬ FiniteDimensional 𝕜 Z ∧
          Nonempty (UnconditionalSchauderBasis ℕ 𝕜 Z) ∧
          ∀ W : Submodule 𝕜 Z, IsClosed (W : Set Z) → W ≠ ⊤ → IsEmpty (W ≃L[𝕜] Z) :=
  Iff.rfl

end ExoticStatements

end PaperLib.Analysis.Normed

end
