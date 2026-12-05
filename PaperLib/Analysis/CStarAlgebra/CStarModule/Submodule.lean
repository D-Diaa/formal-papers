/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.KasparovAssembly.Adjointable.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
public import Mathlib.Topology.ContinuousMap.ContinuousSqrt
public import Mathlib.Topology.UnitInterval

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Orthogonal Complements, Kato's Sum Criterion, and Lance's Closed-Range Theorem

This module develops the submodule geometry and closed-range theory of Hilbert `C*`-modules
(`CStarModule A E`, covering right Hilbert `B`-modules via `A = Bᵐᵒᵖ` and complex Hilbert spaces
via `A = ℂ`), building on `PaperLib.Analysis.KasparovAssembly.Adjointable.Basic`. All results are
proved sorry-free under standard Lean axioms.

## Main definitions

* `PaperLib.CStarModule.orthogonal`: orthogonal complement submodule
  `{x : E | ∀ y ∈ S, ⟪y, x⟫_A = 0}` with norm-closedness and `A`-submodule stability.
* `PaperLib.CStarModule.IsOrthogonallyComplemented`: orthogonally complemented submodules
  (`M ⊔ orthogonal A (M : Set E) = ⊤`).
* `PaperLib.CStarModule.unitIntervalZeroSubmodule`: Wegge-Olsen's benchmark closed submodule
  `{f : C(unitInterval, ℂ) | f 0 = 0}` in `C(unitInterval, ℂ)`.
* `PaperLib.CStarModule.AdjointableMap.ker` and `PaperLib.CStarModule.AdjointableMap.range`:
  kernel and range submodules of bundled adjointable operators.

## Main results

* `PaperLib.ContinuousLinearMap.isClosed_range_of_isClosed_sup` and
  `PaperLib.ContinuousLinearMap.isClosed_coe_range_of_isClosed_sup`: Kato's Banach-space
  closed-range sum criterion (`Disjoint (LinearMap.range T) M` and `LinearMap.range T ⊔ M` closed
  imply `Set.range T` closed).
* `PaperLib.CStarModule.triple_orthogonal`,
  `PaperLib.CStarModule.inner_self_le_inner_add_of_mem_orthogonal`, and
  `PaperLib.CStarModule.norm_le_norm_add_of_mem_orthogonal`: Galois connection laws,
  triple-complement collapse, and Pythagorean inner-product/norm inequalities.
* `PaperLib.CStarModule.IsOrthogonallyComplemented.isCompl`,
  `PaperLib.CStarModule.IsOrthogonallyComplemented.double_orthogonal_eq`,
  `PaperLib.CStarModule.IsOrthogonallyComplemented.isClosed`,
  `PaperLib.CStarModule.orthogonal_unitIntervalZeroSubmodule`, and
  `PaperLib.CStarModule.not_isOrthogonallyComplemented_unitIntervalZeroSubmodule`: complementation
  structure and Wegge-Olsen's non-complemented closed submodule witness.
* `PaperLib.CStarModule.AdjointableMap.ker_symm_eq_orthogonal_range`,
  `PaperLib.CStarModule.AdjointableEnd.ker_star_eq_orthogonal_range`,
  `PaperLib.CStarModule.AdjointableMap.isClosed_range_iff_isClosed_range_symm`,
  `PaperLib.CStarModule.AdjointableEnd.isClosed_range_star_iff`,
  `PaperLib.CStarModule.AdjointableMap.isOrthogonallyComplemented_range_of_isClosed_range`,
  `PaperLib.CStarModule.AdjointableMap.range_eq_orthogonal_ker_symm_of_isClosed_range`, and
  `PaperLib.CStarModule.AdjointableMap.range_symm_eq_orthogonal_ker_of_isClosed_range`:
  kernel-range orthogonality and Lance's closed-range theorem.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Classics in Mathematics, Springer, 1995,
  doi:10.1007/978-3-642-66282-9.
* E. C. Lance, *Hilbert C*-Modules: A Toolkit for Operator Algebraists*, London Math. Soc.
  Lecture Note Ser. 210, Cambridge Univ. Press, 1995, doi:10.1017/CBO9780511526206.
* N. E. Wegge-Olsen, *K-Theory and C*-Algebras: A Friendly Approach*, Oxford Univ. Press, 1993.
* W. L. Paschke, *Inner product modules over B*-algebras*, Trans. Amer. Math. Soc. 182 (1973),
  443–468, doi:10.1090/S0002-9947-1973-0355613-0.
-/

public section

open scoped InnerProductSpace ComplexOrder CStarAlgebra
open Topology

/-! ### 1. Kato's Banach-Space Closed-Range Sum Criterion -/

namespace PaperLib.ContinuousLinearMap

section KatoClosedRangeSum
open _root_.ContinuousLinearMap
variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]

/-- Kato's Banach-space closed-range sum criterion: if `T : X →L[𝕜] Y` is a bounded linear
operator between Banach spaces and `M : Submodule 𝕜 Y` is a closed subspace disjoint from
`LinearMap.range T` whose algebraic sum `LinearMap.range T ⊔ M` is closed in `Y`, then
`Set.range T` is closed in `Y`. -/
theorem isClosed_range_of_isClosed_sup (T : X →L[𝕜] Y) (M : Submodule 𝕜 Y)
    (hM : IsClosed (M : Set Y)) (hdisj : Disjoint (LinearMap.range (T : X →ₗ[𝕜] Y)) M)
    (hsum : IsClosed ((LinearMap.range (T : X →ₗ[𝕜] Y) ⊔ M : Submodule 𝕜 Y) : Set Y)) :
    IsClosed (Set.range T) := by
  let Z : Submodule 𝕜 Y := LinearMap.range (T : X →ₗ[𝕜] Y) ⊔ M
  have : CompleteSpace M := hM.completeSpace_coe
  have : CompleteSpace Z := hsum.completeSpace_coe
  let Φ₀ : X × M →L[𝕜] Y := T.comp (.fst 𝕜 X M) + M.subtypeL.comp (.snd 𝕜 X M)
  let Φ : X × M →L[𝕜] Z :=
    Φ₀.codRestrict Z fun p ↦
      Submodule.add_mem_sup (LinearMap.mem_range_self (T : X →ₗ[𝕜] Y) p.1) p.2.2
  have hΦ_coe : ∀ p : X × M, (Φ p : Y) = T p.1 + (p.2 : Y) := fun _ ↦ rfl
  have hsurj : Function.Surjective Φ := by
    rintro ⟨z, hz⟩
    obtain ⟨r, ⟨x, rfl⟩, m, hm, rfl⟩ := Submodule.mem_sup.mp hz
    exact ⟨(x, ⟨m, hm⟩), Subtype.ext rfl⟩
  have hopen_map : IsOpenMap Φ := Φ.isOpenMap hsurj
  let U : Set (X × M) := Set.univ ×ˢ ({0}ᶜ : Set M)
  have hU : IsOpen U := isOpen_univ.prod isClosed_singleton.isOpen_compl
  have himg : {z : Z | (z : Y) ∉ Set.range T} = Φ '' U := by
    ext z
    constructor
    · intro hz
      obtain ⟨⟨x, m⟩, rfl⟩ := hsurj z
      refine ⟨(x, m), ⟨trivial, ?_⟩, rfl⟩
      rintro rfl
      apply hz
      rw [hΦ_coe]
      simp
    · rintro ⟨⟨x, m⟩, ⟨-, hm0⟩, rfl⟩ ⟨x', hx'⟩
      rw [hΦ_coe] at hx'
      dsimp at hx'
      have hm_eq : (m : Y) = T (x' - x) := by
        rw [map_sub, hx']
        abel
      have hm_mem : (m : Y) ∈ LinearMap.range (T : X →ₗ[𝕜] Y) ⊓ M :=
        ⟨⟨x' - x, hm_eq.symm⟩, m.2⟩
      rw [hdisj.eq_bot, Submodule.mem_bot] at hm_mem
      exact hm0 (Subtype.ext hm_mem)
  have hclosed_Z : IsClosed {z : Z | (z : Y) ∈ Set.range T} := by
    have hcompl : {z : Z | (z : Y) ∈ Set.range T}ᶜ = {z : Z | (z : Y) ∉ Set.range T} := by
      ext z; simp
    rw [← isOpen_compl_iff, hcompl, himg]
    exact hopen_map U hU
  have hval_img : Subtype.val '' {z : Z | (z : Y) ∈ Set.range T} = Set.range T := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · rintro ⟨x, rfl⟩
      refine ⟨⟨T x, Submodule.mem_sup_left (LinearMap.mem_range_self (T : X →ₗ[𝕜] Y) x)⟩, ?_⟩
      exact ⟨⟨x, rfl⟩, rfl⟩
  rw [← hval_img]
  exact hsum.isClosedEmbedding_subtypeVal.isClosedMap _ hclosed_Z

/-- Submodule-carrier spelling of Kato's Banach-space closed-range sum criterion: if `M` is closed,
`Disjoint (LinearMap.range T) M`, and `LinearMap.range T ⊔ M` is closed in `Y`, then
`(LinearMap.range T : Set Y)` is closed in `Y`. -/
theorem isClosed_coe_range_of_isClosed_sup (T : X →L[𝕜] Y) (M : Submodule 𝕜 Y)
    (hM : IsClosed (M : Set Y)) (hdisj : Disjoint (LinearMap.range (T : X →ₗ[𝕜] Y)) M)
    (hsum : IsClosed ((LinearMap.range (T : X →ₗ[𝕜] Y) ⊔ M : Submodule 𝕜 Y) : Set Y)) :
    IsClosed ((LinearMap.range (T : X →ₗ[𝕜] Y) : Submodule 𝕜 Y) : Set Y) := by
  rw [LinearMap.coe_range]
  exact isClosed_range_of_isClosed_sup T M hM hdisj hsum

end KatoClosedRangeSum

end PaperLib.ContinuousLinearMap

/-! ### 2. Orthogonal Complements and Complemented Submodules in `CStarModule A E` -/

namespace PaperLib.CStarModule
open _root_.CStarModule

section OrthogonalBasic
variable (A : Type*) {E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]

/-- The orthogonal complement `{x : E | ∀ y ∈ S, ⟪y, x⟫_A = 0}` of a subset `S ⊆ E` in a Hilbert
`C*`-module `E` over `A`, bundled as a `ℂ`-submodule of `E`. -/
@[expose] def orthogonal (S : Set E) : Submodule ℂ E where
  carrier := {x : E | ∀ y ∈ S, ⟪y, x⟫_A = 0}
  add_mem' {x₁ x₂} hx₁ hx₂ y hy := by
    rw [_root_.CStarModule.inner_add_right, hx₁ y hy, hx₂ y hy, add_zero]
  zero_mem' _ _ := _root_.CStarModule.inner_zero_right
  smul_mem' c {x} hx y hy := by rw [inner_smul_right_complex, hx y hy, smul_zero]

lemma orthogonal_def (S : Set E) :
    orthogonal A S =
      { carrier := {x : E | ∀ y ∈ S, ⟪y, x⟫_A = 0}
        add_mem' := fun {x₁ x₂} hx₁ hx₂ y hy ↦ by
          rw [_root_.CStarModule.inner_add_right, hx₁ y hy, hx₂ y hy, add_zero]
        zero_mem' := fun _ _ ↦ _root_.CStarModule.inner_zero_right
        smul_mem' := fun c {_} hx y hy ↦ by
          rw [inner_smul_right_complex, hx y hy, smul_zero] } := rfl

@[simp, grind =] lemma coe_orthogonal (S : Set E) :
    (orthogonal A S : Set E) = {x : E | ∀ y ∈ S, ⟪y, x⟫_A = 0} := rfl

variable {A}

@[grind =] lemma mem_orthogonal_iff {S : Set E} {x : E} :
    x ∈ orthogonal A S ↔ ∀ y ∈ S, ⟪y, x⟫_A = 0 := Iff.rfl

/-- Symmetric membership characterization of `orthogonal A S` with `x` in the first inner-product
slot. -/
lemma mem_orthogonal_iff' {S : Set E} {x : E} :
    x ∈ orthogonal A S ↔ ∀ y ∈ S, ⟪x, y⟫_A = 0 := by
  simp only [mem_orthogonal_iff]
  refine forall₂_congr fun y _ ↦ ?_
  rw [← star_eq_zero, star_inner]

/-- Every orthogonal complement `orthogonal A S` is invariant under the `A`-scalar action on `E`. -/
lemma op_smul_mem_orthogonal {S : Set E} {x : E} (hx : x ∈ orthogonal A S) (a : A) :
    a • x ∈ orthogonal A S := fun y hy ↦ by
  rw [inner_op_smul_right, hx y hy, mul_zero]

variable (A)

/-- Antitonicity of `orthogonal A`: if `S ⊆ T`, then `orthogonal A T ≤ orthogonal A S`. -/
lemma orthogonal_anti {S T : Set E} (h : S ⊆ T) : orthogonal A T ≤ orthogonal A S :=
  fun _ hx y hy ↦ hx y (h hy)

/-- Every subset `S ⊆ E` is contained in its double orthogonal complement. -/
lemma subset_double_orthogonal (S : Set E) :
    S ⊆ (orthogonal A (orthogonal A S : Set E) : Set E) :=
  fun x hx _ hy ↦ (mem_orthogonal_iff'.mp hy) x hx

/-- Submodule inequality `M ≤ orthogonal A (orthogonal A M)` for any `ℂ`-submodule `M` of `E`. -/
lemma le_double_orthogonal (M : Submodule ℂ E) :
    M ≤ orthogonal A (orthogonal A (M : Set E) : Set E) :=
  subset_double_orthogonal A (M : Set E)

/-- Triple orthogonal complement collapse `Sᗮᗮᗮ = Sᗮ`. -/
@[grind =] theorem triple_orthogonal (S : Set E) :
    orthogonal A (orthogonal A (orthogonal A S : Set E) : Set E) = orthogonal A S :=
  le_antisymm (orthogonal_anti A (subset_double_orthogonal A S))
    (subset_double_orthogonal A (orthogonal A S : Set E))

@[simp, grind =] lemma orthogonal_empty : orthogonal A (∅ : Set E) = ⊤ := by
  ext x; simp [mem_orthogonal_iff]

@[simp, grind =] lemma orthogonal_singleton_zero : orthogonal A ({0} : Set E) = ⊤ := by
  ext x; simp [mem_orthogonal_iff]

/-- The orthogonal complement of the bottom submodule `⊥` is `⊤`. -/
lemma orthogonal_bot : orthogonal A ((⊥ : Submodule ℂ E) : Set E) = ⊤ := by
  simp

@[simp, grind =] lemma orthogonal_univ : orthogonal A (Set.univ : Set E) = ⊥ := by
  ext x
  simp only [mem_orthogonal_iff, Set.mem_univ, forall_true_left, Submodule.mem_bot]
  exact ⟨eq_zero_of_forall_inner_left A,
    fun h _ ↦ by rw [h, _root_.CStarModule.inner_zero_right]⟩

/-- The orthogonal complement of the top submodule `⊤` is `⊥`. -/
lemma orthogonal_top : orthogonal A ((⊤ : Submodule ℂ E) : Set E) = ⊥ := by
  simp

/-- Any submodule `M` of a Hilbert `C*`-module is disjoint from its orthogonal complement. -/
theorem disjoint_orthogonal (M : Submodule ℂ E) : Disjoint M (orthogonal A (M : Set E)) :=
  Submodule.disjoint_def.mpr fun _ hx hx' ↦ inner_self.mp (hx' _ hx)

/-- Symmetric disjointness `Disjoint (orthogonal A M) M`. -/
lemma disjoint_orthogonal_left (M : Submodule ℂ E) : Disjoint (orthogonal A (M : Set E)) M :=
  (disjoint_orthogonal A M).symm

/-- Pythagorean `A`-inner-product identity `⟪x + y, x + y⟫_A = ⟪x, x⟫_A + ⟪y, y⟫_A` for orthogonal
vectors `⟪x, y⟫_A = 0`. -/
lemma inner_add_self_of_inner_eq_zero {x y : E} (h : ⟪x, y⟫_A = 0) :
    ⟪x + y, x + y⟫_A = ⟪x, x⟫_A + ⟪y, y⟫_A := by
  have hyx : ⟪y, x⟫_A = 0 := by rw [← star_inner, h, star_zero]
  rw [_root_.CStarModule.inner_add_left, _root_.CStarModule.inner_add_right,
    _root_.CStarModule.inner_add_right, h, hyx, add_zero, zero_add]

end OrthogonalBasic

section OrthogonalTopologicalAndOrder
variable (A : Type*) {E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]

/-- Every orthogonal complement `orthogonal A S` is norm-closed in `E`. -/
theorem isClosed_orthogonal (S : Set E) : IsClosed (orthogonal A S : Set E) := by
  have heq : (orthogonal A S : Set E) = ⋂ y ∈ S, {x : E | ⟪y, x⟫_A = 0} := by
    ext x; simp
  rw [heq]
  exact isClosed_biInter fun y _ ↦ isClosed_eq (by fun_prop) continuous_const

/-- The norm closure of `S` is contained in its double orthogonal complement. -/
theorem closure_subset_double_orthogonal (S : Set E) :
    closure S ⊆ (orthogonal A (orthogonal A S : Set E) : Set E) :=
  closure_minimal (subset_double_orthogonal A S) (isClosed_orthogonal A _)

/-- The topological closure of any submodule `M` is contained in its double orthogonal
complement. -/
theorem topologicalClosure_le_double_orthogonal (M : Submodule ℂ E) :
    M.topologicalClosure ≤ orthogonal A (orthogonal A (M : Set E) : Set E) :=
  M.topologicalClosure_minimal (subset_double_orthogonal A (M : Set E)) (isClosed_orthogonal A _)

/-- Taking the norm closure of `S` does not change `orthogonal A S`. -/
@[simp, grind =] theorem orthogonal_closure (S : Set E) :
    orthogonal A (closure S) = orthogonal A S := by
  refine le_antisymm (orthogonal_anti A subset_closure) fun x hx ↦ ?_
  rw [mem_orthogonal_iff]
  have hcl : IsClosed {y : E | ⟪y, x⟫_A = 0} := isClosed_eq (by fun_prop) continuous_const
  exact closure_minimal (fun y hy ↦ hx y hy) hcl

/-- Taking `Submodule.topologicalClosure` does not change `orthogonal A`. -/
theorem orthogonal_topologicalClosure (M : Submodule ℂ E) :
    orthogonal A (M.topologicalClosure : Set E) = orthogonal A (M : Set E) := by
  rw [Submodule.topologicalClosure_coe, orthogonal_closure]

variable {A}

/-- Pythagorean `A`-valued inner-product inequality: if `⟪x, y⟫_A = 0`, then
`⟪x, x⟫_A ≤ ⟪x + y, x + y⟫_A`. -/
theorem inner_self_le_inner_add_of_mem_orthogonal {x y : E} (h : ⟪x, y⟫_A = 0) :
    ⟪x, x⟫_A ≤ ⟪x + y, x + y⟫_A := by
  rw [inner_add_self_of_inner_eq_zero A h]
  exact le_add_of_nonneg_right inner_self_nonneg

/-- Right-summand Pythagorean `A`-valued inner-product inequality: if `⟪x, y⟫_A = 0`, then
`⟪y, y⟫_A ≤ ⟪x + y, x + y⟫_A`. -/
theorem inner_self_right_le_inner_add_of_mem_orthogonal {x y : E} (h : ⟪x, y⟫_A = 0) :
    ⟪y, y⟫_A ≤ ⟪x + y, x + y⟫_A := by
  rw [inner_add_self_of_inner_eq_zero A h]
  exact le_add_of_nonneg_left inner_self_nonneg

/-- Pythagorean norm inequality in a Hilbert `C*`-module: if `⟪x, y⟫_A = 0`, then
`‖x‖ ≤ ‖x + y‖`. -/
theorem norm_le_norm_add_of_mem_orthogonal {x y : E} (h : ⟪x, y⟫_A = 0) :
    ‖x‖ ≤ ‖x + y‖ := by
  have hsq : ‖x‖ ^ 2 ≤ ‖x + y‖ ^ 2 := by
    rw [norm_sq_eq A, norm_sq_eq A]
    exact CStarAlgebra.norm_le_norm_of_le_of_nonneg
      (inner_self_le_inner_add_of_mem_orthogonal h) inner_self_nonneg
  exact (pow_le_pow_iff_left₀ (norm_nonneg x) (norm_nonneg (x + y)) two_ne_zero).mp hsq

/-- Right-summand Pythagorean norm inequality in a Hilbert `C*`-module: if `⟪x, y⟫_A = 0`, then
`‖y‖ ≤ ‖x + y‖`. -/
theorem norm_right_le_norm_add_of_mem_orthogonal {x y : E} (h : ⟪x, y⟫_A = 0) :
    ‖y‖ ≤ ‖x + y‖ := by
  have hyx : ⟪y, x⟫_A = 0 := by rw [← star_inner, h, star_zero]
  simpa [add_comm] using norm_le_norm_add_of_mem_orthogonal hyx

end OrthogonalTopologicalAndOrder

/-! ### Orthogonally Complemented Submodules and Wegge-Olsen's Counterexample -/

section OrthogonallyComplemented
variable (A : Type*) {E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]

/-- A `ℂ`-submodule `M` of a Hilbert `C*`-module `E` over `A` is orthogonally complemented if
`M ⊔ orthogonal A (M : Set E) = ⊤` (equivalently `E = M ⊕ Mᗮ`). -/
@[expose] def IsOrthogonallyComplemented (M : Submodule ℂ E) : Prop :=
  M ⊔ orthogonal A (M : Set E) = ⊤

lemma isOrthogonallyComplemented_def (M : Submodule ℂ E) :
    IsOrthogonallyComplemented A M = (M ⊔ orthogonal A (M : Set E) = ⊤) := rfl

variable {A}

@[simp, grind =] lemma isOrthogonallyComplemented_iff {M : Submodule ℂ E} :
    IsOrthogonallyComplemented A M ↔ M ⊔ orthogonal A (M : Set E) = ⊤ := Iff.rfl

/-- Elementwise decomposition characterization of `IsOrthogonallyComplemented A M`: every `x : E`
splits as `m + n` with `m ∈ M` and `n ∈ orthogonal A (M : Set E)`. -/
theorem isOrthogonallyComplemented_iff_forall_exists_add {M : Submodule ℂ E} :
    IsOrthogonallyComplemented A M ↔
      ∀ x : E, ∃ m ∈ M, ∃ n ∈ orthogonal A (M : Set E), m + n = x := by
  rw [isOrthogonallyComplemented_iff, eq_top_iff]
  refine ⟨fun h x ↦ Submodule.mem_sup.mp (h trivial), fun h x _ ↦ Submodule.mem_sup.mpr (h x)⟩

/-- An orthogonally complemented submodule `M` forms a lattice complement pair `IsCompl` with
`orthogonal A (M : Set E)`. -/
theorem IsOrthogonallyComplemented.isCompl {M : Submodule ℂ E}
    (h : IsOrthogonallyComplemented A M) : IsCompl M (orthogonal A (M : Set E)) :=
  ⟨disjoint_orthogonal A M, codisjoint_iff.mpr h⟩

/-- Every orthogonally complemented submodule equals its double orthogonal complement. -/
theorem IsOrthogonallyComplemented.double_orthogonal_eq {M : Submodule ℂ E}
    (h : IsOrthogonallyComplemented A M) :
    M = orthogonal A (orthogonal A (M : Set E) : Set E) := by
  refine le_antisymm (le_double_orthogonal A M) fun x hx ↦ ?_
  obtain ⟨m, hm, n, hn, rfl⟩ := isOrthogonallyComplemented_iff_forall_exists_add.mp h x
  have hn_mem : n ∈ orthogonal A (orthogonal A (M : Set E) : Set E) := by
    have hm' : m ∈ orthogonal A (orthogonal A (M : Set E) : Set E) :=
      le_double_orthogonal A M hm
    simpa using sub_mem hx hm'
  have hn0 : n = 0 :=
    Submodule.disjoint_def.mp (disjoint_orthogonal A (orthogonal A (M : Set E))) n hn hn_mem
  simpa [hn0] using hm

/-- If `M` is orthogonally complemented, then `orthogonal A (M : Set E)` is also orthogonally
complemented. -/
theorem IsOrthogonallyComplemented.orthogonal {M : Submodule ℂ E}
    (h : IsOrthogonallyComplemented A M) :
    IsOrthogonallyComplemented A (orthogonal A (M : Set E)) := by
  rw [isOrthogonallyComplemented_iff, ← h.double_orthogonal_eq, sup_comm]
  exact h

/-- Every orthogonally complemented submodule of a Hilbert `C*`-module is automatically
norm-closed. -/
theorem IsOrthogonallyComplemented.isClosed [StarOrderedRing A] {M : Submodule ℂ E}
    (h : IsOrthogonallyComplemented A M) : IsClosed (M : Set E) := by
  rw [h.double_orthogonal_eq]
  exact isClosed_orthogonal A _

/-- The zero submodule `⊥` is orthogonally complemented in any Hilbert `C*`-module. -/
lemma isOrthogonallyComplemented_bot :
    IsOrthogonallyComplemented A (⊥ : Submodule ℂ E) := by
  simp [IsOrthogonallyComplemented]

/-- The full submodule `⊤` is orthogonally complemented in any Hilbert `C*`-module. -/
lemma isOrthogonallyComplemented_top :
    IsOrthogonallyComplemented A (⊤ : Submodule ℂ E) := by
  simp [IsOrthogonallyComplemented]

end OrthogonallyComplemented

section WeggeOlsenBenchmark

/-- Wegge-Olsen's benchmark submodule `{f ∈ C([0, 1], ℂ) | f 0 = 0}` inside `C(unitInterval, ℂ)`. -/
@[expose] def unitIntervalZeroSubmodule : Submodule ℂ C(unitInterval, ℂ) where
  carrier := {f : C(unitInterval, ℂ) | f 0 = 0}
  add_mem' {f g} hf hg := by change f 0 + g 0 = 0; rw [hf, hg, add_zero]
  zero_mem' := rfl
  smul_mem' c {f} hf := by change c • f 0 = 0; rw [hf, smul_zero]

lemma unitIntervalZeroSubmodule_def :
    unitIntervalZeroSubmodule =
      { carrier := {f : C(unitInterval, ℂ) | f 0 = 0}
        add_mem' := fun {f g} hf hg ↦ by change f 0 + g 0 = 0; rw [hf, hg, add_zero]
        zero_mem' := rfl
        smul_mem' := fun c {f} hf ↦ by change c • f 0 = 0; rw [hf, smul_zero] } := rfl

@[simp, grind =] lemma coe_unitIntervalZeroSubmodule :
    (unitIntervalZeroSubmodule : Set C(unitInterval, ℂ)) = {f : C(unitInterval, ℂ) | f 0 = 0} :=
  rfl

@[simp, grind =] lemma mem_unitIntervalZeroSubmodule_iff {f : C(unitInterval, ℂ)} :
    f ∈ unitIntervalZeroSubmodule ↔ f 0 = 0 := Iff.rfl

/-- `unitIntervalZeroSubmodule` is norm-closed in `C(unitInterval, ℂ)`. -/
theorem isClosed_unitIntervalZeroSubmodule :
    IsClosed (unitIntervalZeroSubmodule : Set C(unitInterval, ℂ)) :=
  isClosed_eq (continuous_eval_const (0 : unitInterval)) continuous_const

/-- In `C(unitInterval, ℂ)` viewed as a Hilbert `C*`-module over itself, the closed submodule
`{f | f 0 = 0}` has trivial orthogonal complement `⊥`. -/
theorem orthogonal_unitIntervalZeroSubmodule :
    orthogonal C(unitInterval, ℂ)
      (unitIntervalZeroSubmodule : Set C(unitInterval, ℂ)) = ⊥ := by
  ext g
  simp only [mem_orthogonal_iff, Submodule.mem_bot]
  refine ⟨fun hg ↦ ?_, fun hg _ _ ↦ by rw [hg, _root_.CStarModule.inner_zero_right]⟩
  let u : C(unitInterval, ℂ) := ⟨fun t : unitInterval ↦ ((t : ℝ) : ℂ), by fun_prop⟩
  have hu0 : u 0 = 0 := by simp [u]
  have hgu : ⟪u, g⟫_C(unitInterval, ℂ) = 0 := hg u hu0
  have hpos : ∀ t : unitInterval, (0 : ℝ) < (t : ℝ) → g t = 0 := by
    intro t ht
    have hval : (⟪u, g⟫_C(unitInterval, ℂ)) t = 0 := by rw [hgu]; rfl
    rw [WithCStarModule.inner_def, ContinuousMap.mul_apply, ContinuousMap.star_apply] at hval
    have hut : star (u t) ≠ 0 := by
      change (starRingEnd ℂ) ((t : ℝ) : ℂ) ≠ 0
      simp [ht.ne']
    exact (mul_eq_zero.mp hval).resolve_right hut
  ext t
  rcases eq_or_lt_of_le (unitInterval.nonneg t) with ht0 | ht_pos
  · have ht_eq : t = 0 := Subtype.ext ht0.symm
    subst ht_eq
    by_contra hg0
    have hg0_pos : 0 < ‖g 0‖ := norm_pos_iff.mpr hg0
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousAt_iff.mp g.continuous.continuousAt ‖g 0‖ hg0_pos
    let r : ℝ := min (δ / 2) (1 / 2)
    have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (by norm_num)
    have hr_le : r ≤ 1 := (min_le_right _ _).trans (by norm_num)
    let t₁ : unitInterval := ⟨r, hr_pos.le, hr_le⟩
    have hdist : dist t₁ 0 < δ := by
      change |r - 0| < δ
      rw [sub_zero, abs_of_pos hr_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
    have hlt := hδ hdist
    rw [hpos t₁ hr_pos, dist_zero_left] at hlt
    exact lt_irrefl _ hlt
  · exact hpos t ht_pos

/-- Wegge-Olsen's benchmark theorem: the closed submodule `{f ∈ C([0, 1], ℂ) | f 0 = 0}` is not
orthogonally complemented in `C(unitInterval, ℂ)`. -/
theorem not_isOrthogonallyComplemented_unitIntervalZeroSubmodule :
    ¬ IsOrthogonallyComplemented C(unitInterval, ℂ) unitIntervalZeroSubmodule := by
  intro h
  rw [isOrthogonallyComplemented_iff, orthogonal_unitIntervalZeroSubmodule, sup_bot_eq] at h
  have h1 : (1 : C(unitInterval, ℂ)) ∈ unitIntervalZeroSubmodule := by
    rw [h]; trivial
  rw [mem_unitIntervalZeroSubmodule_iff, ContinuousMap.one_apply] at h1
  exact one_ne_zero h1

end WeggeOlsenBenchmark

/-! ### 3. Kernel, Range, and Lance's Closed-Range Theorem on `AdjointableMap` -/

namespace AdjointableMap

section KerRangeBasic
open _root_.CStarModule.AdjointableMap
variable {A E F G : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul A G] [CStarModule A G]

/-- Kernel submodule `{x : E | T x = 0}` of a bundled adjointable map `T : AdjointableMap A E F`. -/
@[expose] def ker (T : _root_.CStarModule.AdjointableMap A E F) : Submodule ℂ E :=
  LinearMap.ker (T.toContinuousLinearMap : E →ₗ[ℂ] F)

/-- Range submodule `{T x | x : E}` of a bundled adjointable map `T : AdjointableMap A E F`. -/
@[expose] def range (T : _root_.CStarModule.AdjointableMap A E F) : Submodule ℂ F :=
  LinearMap.range (T.toContinuousLinearMap : E →ₗ[ℂ] F)

lemma ker_def (T : _root_.CStarModule.AdjointableMap A E F) :
    ker T = LinearMap.ker (T.toContinuousLinearMap : E →ₗ[ℂ] F) := rfl

lemma range_def (T : _root_.CStarModule.AdjointableMap A E F) :
    range T = LinearMap.range (T.toContinuousLinearMap : E →ₗ[ℂ] F) := rfl

@[simp, grind =] lemma mem_ker {T : _root_.CStarModule.AdjointableMap A E F} {x : E} :
    x ∈ ker T ↔ T x = 0 := Iff.rfl

@[simp, grind =] lemma mem_range {T : _root_.CStarModule.AdjointableMap A E F} {y : F} :
    y ∈ range T ↔ ∃ x : E, T x = y := Iff.rfl

lemma mem_range_self (T : _root_.CStarModule.AdjointableMap A E F) (x : E) : T x ∈ range T :=
  ⟨x, rfl⟩

@[simp, grind =] lemma coe_range (T : _root_.CStarModule.AdjointableMap A E F) :
    (range T : Set F) = Set.range T := rfl

/-- The kernel of any bundled adjointable map is norm-closed. -/
theorem isClosed_ker (T : _root_.CStarModule.AdjointableMap A E F) : IsClosed (ker T : Set E) :=
  T.toContinuousLinearMap.isClosed_ker

/-- The kernel of an adjointable map is invariant under the `A`-scalar action. -/
lemma op_smul_mem_ker (T : _root_.CStarModule.AdjointableMap A E F) {x : E}
    (hx : x ∈ ker T) (a : A) : a • x ∈ ker T := by
  rw [mem_ker, T.map_op_smul, mem_ker.mp hx, op_smul_zero]

/-- The range of an adjointable map is invariant under the `A`-scalar action. -/
lemma op_smul_mem_range (T : _root_.CStarModule.AdjointableMap A E F) {y : F}
    (hy : y ∈ range T) (a : A) : a • y ∈ range T := by
  obtain ⟨x, rfl⟩ := hy
  exact ⟨a • x, T.map_op_smul a x⟩

@[simp, grind =] lemma ker_id : ker (id : _root_.CStarModule.AdjointableMap A E E) = ⊥ :=
  LinearMap.ker_id

@[simp, grind =] lemma range_id : range (id : _root_.CStarModule.AdjointableMap A E E) = ⊤ :=
  LinearMap.range_id

@[simp, grind =] lemma ker_zero : ker (0 : _root_.CStarModule.AdjointableMap A E F) = ⊤ :=
  LinearMap.ker_zero

@[simp, grind =] lemma range_zero : range (0 : _root_.CStarModule.AdjointableMap A E F) = ⊥ :=
  LinearMap.range_zero

/-- Monotonicity of kernels under composition: `ker T ≤ ker (S.comp T)`. -/
lemma ker_comp_le (S : _root_.CStarModule.AdjointableMap A F G)
    (T : _root_.CStarModule.AdjointableMap A E F) : ker T ≤ ker (S.comp T) :=
  fun _ hx ↦ by rw [mem_ker, comp_apply, mem_ker.mp hx, map_zero]

/-- Containment of ranges under composition: `range (S.comp T) ≤ range S`. -/
lemma range_comp_le (S : _root_.CStarModule.AdjointableMap A F G)
    (T : _root_.CStarModule.AdjointableMap A E F) : range (S.comp T) ≤ range S :=
  fun _ ⟨x, hx⟩ ↦ ⟨T x, hx⟩

/-- Kernel identity `ker (T.symm.comp T) = ker T` for any adjointable map `T`. -/
@[simp, grind =] theorem ker_symm_comp_self (T : _root_.CStarModule.AdjointableMap A E F) :
    ker (T.symm.comp T) = ker T := by
  refine le_antisymm (fun x hx ↦ ?_) (ker_comp_le T.symm T)
  rw [mem_ker] at hx ⊢
  refine inner_self (A := A).mp ?_
  rw [T.inner_map_left, ← symm_apply, ← comp_apply, hx, _root_.CStarModule.inner_zero_right]

/-- Kernel-range orthogonality `ker(T*) = (range T)ᗮ` for any bundled adjointable map `T`. -/
theorem ker_symm_eq_orthogonal_range (T : _root_.CStarModule.AdjointableMap A E F) :
    ker T.symm = orthogonal A (range T : Set F) := by
  ext y
  simp only [mem_ker, mem_orthogonal_iff, coe_range, Set.forall_mem_range]
  refine ⟨fun hy x ↦ by
    rw [T.inner_map_left, ← symm_apply, hy, _root_.CStarModule.inner_zero_right], fun h ↦ ?_⟩
  exact eq_zero_of_forall_inner_left A fun x ↦ by rw [symm_apply, ← T.inner_map_left]; exact h x

/-- Symmetric kernel-range orthogonality `ker T = (range T*)ᗮ`. -/
theorem ker_eq_orthogonal_range_symm (T : _root_.CStarModule.AdjointableMap A E F) :
    ker T = orthogonal A (range T.symm : Set E) := by
  simpa using ker_symm_eq_orthogonal_range T.symm

/-- Double-complement identity `(ker T*)ᗮ = (range T)ᗮᗮ`. -/
theorem orthogonal_ker_symm_eq_double_orthogonal_range
    (T : _root_.CStarModule.AdjointableMap A E F) :
    orthogonal A (ker T.symm : Set F) =
      orthogonal A (orthogonal A (range T : Set F) : Set F) := by
  rw [ker_symm_eq_orthogonal_range T]

/-- Symmetric double-complement identity `(ker T)ᗮ = (range T*)ᗮᗮ`. -/
theorem orthogonal_ker_eq_double_orthogonal_range_symm
    (T : _root_.CStarModule.AdjointableMap A E F) :
    orthogonal A (ker T : Set E) =
      orthogonal A (orthogonal A (range T.symm : Set E) : Set E) := by
  rw [ker_eq_orthogonal_range_symm T]

/-- Inclusion `closure(range T) ≤ (ker T*)ᗮ` for any adjointable map `T`. -/
theorem topologicalClosure_range_le_orthogonal_ker_symm [StarOrderedRing A]
    (T : _root_.CStarModule.AdjointableMap A E F) :
    (range T).topologicalClosure ≤ orthogonal A (ker T.symm : Set F) := by
  rw [orthogonal_ker_symm_eq_double_orthogonal_range T]
  exact topologicalClosure_le_double_orthogonal A (range T)

/-- Symmetric inclusion `closure(range T*) ≤ (ker T)ᗮ`. -/
theorem topologicalClosure_range_symm_le_orthogonal_ker [StarOrderedRing A]
    (T : _root_.CStarModule.AdjointableMap A E F) :
    (range T.symm).topologicalClosure ≤ orthogonal A (ker T : Set E) :=
  topologicalClosure_range_le_orthogonal_ker_symm T.symm

end KerRangeBasic

/-! ### Lance's Closed-Range Theorem -/

section LanceClosedRange
open _root_.CStarModule.AdjointableMap
variable {A E F : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F] [CompleteSpace F]

/-- Functional-calculus density of `(T* T)(closure(range T*))` in `range T*`: for every `y : F`,
`T* y` belongs to the norm closure of `(T* T) '' closure(range T*)`. -/
private lemma symm_apply_mem_closure_image_symm_comp_self
    (T : _root_.CStarModule.AdjointableMap A E F) (y : F) :
    T.symm y ∈ closure ((T.symm.comp T) '' ((range T.symm).topologicalClosure : Set E)) := by
  let P : AdjointableEnd A F := T.comp T.symm
  have hP : IsSelfAdjoint P := by
    rw [IsSelfAdjoint, star_def, symm_comp, symm_symm]
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt ((‖y‖ ^ 2 / ε ^ 2) ^ 2)
  let c : ℝ := (n : ℝ) + 1
  have hc_pos : 0 < c := by positivity
  let h : ℝ → ℝ := fun t ↦ c / (1 + c * t ^ 2)
  let k : ℝ → ℝ := fun t ↦ 1 / (1 + c * t ^ 2)
  have hh_cont : Continuous h := by
    refine continuous_const.div ?_ fun t ↦ by positivity
    fun_prop
  have hk_cont : Continuous k := by
    refine continuous_const.div ?_ fun t ↦ by positivity
    fun_prop
  have hk_eq : k = fun t : ℝ ↦ 1 - t ^ 2 * h t := by
    ext t
    dsimp [h, k]
    have hden : 1 + c * t ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hcfc_k : cfc k P = 1 - P ^ 2 * cfc h P := by
    rw [hk_eq, cfc_sub _ _ P continuous_const.continuousOn (by fun_prop),
      cfc_const_one ℝ P, cfc_mul _ _ P (by fun_prop) hh_cont.continuousOn, cfc_pow_id P 2]
  let K : AdjointableEnd A F := cfc k P
  have hK_sa : IsSelfAdjoint K := cfc_predicate (R := ℝ) k P
  let u : E := T.symm ((P * cfc h P) y)
  have hu_mem : u ∈ ((range T.symm).topologicalClosure : Set E) :=
    (range T.symm).le_topologicalClosure ⟨(P * cfc h P) y, rfl⟩
  refine ⟨(T.symm.comp T) u, ⟨u, hu_mem, rfl⟩, ?_⟩
  have hdiff : T.symm y - (T.symm.comp T) u = T.symm (K y) := by
    have hmul : (T.symm.comp T) u = T.symm ((P ^ 2 * cfc h P) y) := by
      change T.symm (T (T.symm (P (cfc h P y)))) = T.symm ((P ^ 2 * cfc h P) y)
      rw [sq, mul_assoc, _root_.CStarModule.AdjointableMap.mul_apply,
        _root_.CStarModule.AdjointableMap.mul_apply]
      rfl
    rw [hmul, ← map_sub]
    congr 1
    dsimp [K]
    rw [hcfc_k, sub_apply', _root_.CStarModule.AdjointableMap.one_apply,
      _root_.CStarModule.AdjointableMap.mul_apply]
  have hKPK : K * P * K = cfc (fun t : ℝ ↦ k t * t * k t) P := by
    have hPid : K * P * K = cfc k P * cfc (_root_.id : ℝ → ℝ) P * cfc k P := by
      rw [cfc_id ℝ P]
    rw [hPid, ← cfc_mul _ _ P hk_cont.continuousOn continuous_id.continuousOn,
      ← cfc_mul _ _ P (by fun_prop) hk_cont.continuousOn]
    rfl
  have hbound_fn : ∀ t ∈ spectrum ℝ P, ‖k t * t * k t‖ ≤ 1 / (2 * Real.sqrt c) := by
    intro t _
    rw [Real.norm_eq_abs]
    dsimp [k]
    rw [abs_mul, abs_mul]
    have hden_pos : 0 < 1 + c * t ^ 2 := by positivity
    have hden_ge_one : 1 ≤ 1 + c * t ^ 2 := by
      linarith [sq_nonneg t, mul_nonneg hc_pos.le (sq_nonneg t)]
    have hamgm : 2 * Real.sqrt c * |t| ≤ 1 + c * t ^ 2 := by
      have hsq_nonneg : 0 ≤ (1 - Real.sqrt c * |t|) ^ 2 := sq_nonneg _
      have hsc : (Real.sqrt c * |t|) ^ 2 = c * t ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hc_pos.le, sq_abs]
      linarith
    have hprod : 2 * Real.sqrt c * |t| ≤ (1 + c * t ^ 2) * (1 + c * t ^ 2) := by
      calc 2 * Real.sqrt c * |t|
          = (2 * Real.sqrt c * |t|) * 1 := (mul_one _).symm
        _ ≤ (1 + c * t ^ 2) * (1 + c * t ^ 2) :=
            mul_le_mul hamgm hden_ge_one zero_le_one hden_pos.le
    rw [abs_of_pos (one_div_pos.mpr hden_pos)]
    have hlhs : 1 / (1 + c * t ^ 2) * |t| * (1 / (1 + c * t ^ 2)) =
        |t| / ((1 + c * t ^ 2) * (1 + c * t ^ 2)) := by
      field_simp
    rw [hlhs, div_le_div_iff₀ (mul_pos hden_pos hden_pos) (by positivity)]
    linarith
  have hnorm_KPK : ‖K * P * K‖ ≤ 1 / (2 * Real.sqrt c) := by
    rw [hKPK]
    exact norm_cfc_le (by positivity) hbound_fn
  have hK_adj : K.adjoint = K.toContinuousLinearMap := by
    have h1 : star K = K := hK_sa
    exact congrArg toContinuousLinearMap h1
  have hsq_est : ‖T.symm (K y)‖ ^ 2 ≤ (1 / (2 * Real.sqrt c)) * ‖y‖ ^ 2 := by
    calc ‖T.symm (K y)‖ ^ 2
        = ‖⟪T.symm (K y), T.symm (K y)⟫_A‖ := norm_sq_eq A
      _ = ‖⟪K y, P (K y)⟫_A‖ := by rw [T.symm.inner_map_left, adjoint_symm]; rfl
      _ = ‖⟪y, (K * P * K) y⟫_A‖ := by
          rw [K.inner_map_left, hK_adj, toContinuousLinearMap_apply, mul_assoc,
            _root_.CStarModule.AdjointableMap.mul_apply,
            _root_.CStarModule.AdjointableMap.mul_apply]
      _ ≤ ‖y‖ * ‖(K * P * K) y‖ := norm_inner_le F
      _ ≤ ‖y‖ * (‖K * P * K‖ * ‖y‖) := by gcongr; exact (K * P * K).le_opNorm y
      _ = ‖K * P * K‖ * ‖y‖ ^ 2 := by ring
      _ ≤ (1 / (2 * Real.sqrt c)) * ‖y‖ ^ 2 := by gcongr
  rw [dist_eq_norm, hdiff]
  have hlt_sq : (1 / (2 * Real.sqrt c)) * ‖y‖ ^ 2 < ε ^ 2 := by
    have hc_gt : (‖y‖ ^ 2 / ε ^ 2) ^ 2 < c := by
      dsimp [c]
      linarith
    have hsqrt_gt : ‖y‖ ^ 2 / ε ^ 2 < Real.sqrt c := by
      rwa [← Real.sqrt_lt_sqrt_iff (sq_nonneg _), Real.sqrt_sq (by positivity)] at hc_gt
    have h2sqrt : ‖y‖ ^ 2 / ε ^ 2 < 2 * Real.sqrt c := by
      have : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
      linarith
    rw [div_lt_iff₀ (by positivity)] at h2sqrt
    rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity)]
    linarith
  have hlt : ‖T.symm (K y)‖ ^ 2 < ε ^ 2 := hsq_est.trans_lt hlt_sq
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hlt

variable [CompleteSpace E]

/-- Core step of Lance's closed-range theorem: if `T : AdjointableMap A E F` between complete
Hilbert `C*`-modules has closed range, then `range T.symm` is closed in `E` and orthogonally
complemented in `E`. -/
private theorem isClosed_and_complemented_range_symm_of_isClosed_range
    {T : _root_.CStarModule.AdjointableMap A E F} (hT : IsClosed (range T : Set F)) :
    IsClosed (range T.symm : Set E) ∧ IsOrthogonallyComplemented A (range T.symm) := by
  let H : Submodule ℂ F := range T
  have : CompleteSpace H := hT.completeSpace_coe
  let T₀ : E →L[ℂ] H := T.toContinuousLinearMap.codRestrict H (mem_range_self T)
  have hsurj : Function.Surjective T₀ := fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
  obtain ⟨C, hC_pos, hC⟩ := T₀.exists_preimage_norm_le hsurj
  let M : Submodule ℂ E := (range T.symm).topologicalClosure
  have hM_closed : IsClosed (M : Set E) := (range T.symm).isClosed_topologicalClosure
  have : CompleteSpace M := hM_closed.completeSpace_coe
  have hM_orth : orthogonal A (M : Set E) = ker T := by
    rw [orthogonal_topologicalClosure, ← ker_eq_orthogonal_range_symm T]
  have hbound_T : ∀ x : M, ‖(x : E)‖ ≤ C * ‖T x‖ := by
    intro x
    obtain ⟨w, hw_eq, hw_norm⟩ := hC ⟨T x, mem_range_self T x⟩
    have hTw : T w = T x := congrArg Subtype.val hw_eq
    have hw_sub : w - (x : E) ∈ orthogonal A (M : Set E) := by
      rw [hM_orth, mem_ker, map_sub, hTw, sub_self]
    have hinner0 : ⟪(x : E), w - (x : E)⟫_A = 0 :=
      (mem_orthogonal_iff.mp hw_sub) x x.2
    calc ‖(x : E)‖
        ≤ ‖(x : E) + (w - (x : E))‖ := norm_le_norm_add_of_mem_orthogonal hinner0
      _ = ‖w‖ := by rw [add_sub_cancel]
      _ ≤ C * ‖(⟨T x, mem_range_self T x⟩ : H)‖ := hw_norm
      _ = C * ‖T x‖ := rfl
  have hbound_TT : ∀ x : M, ‖(x : E)‖ ≤ C ^ 2 * ‖(T.symm.comp T) x‖ := by
    intro x
    by_cases hTx : T x = 0
    · have hx0 : ‖(x : E)‖ ≤ 0 := by simpa [hTx] using hbound_T x
      have hx_eq : (x : E) = 0 := norm_le_zero_iff.mp hx0
      simp [hx_eq]
    · have hTx_pos : 0 < ‖T x‖ := norm_pos_iff.mpr hTx
      have hsq : ‖T x‖ ^ 2 ≤ C * ‖T x‖ * ‖(T.symm.comp T) x‖ := by
        calc ‖T x‖ ^ 2
            = ‖⟪T x, T x⟫_A‖ := norm_sq_eq A
          _ = ‖⟪(x : E), (T.symm.comp T) x⟫_A‖ := by
              rw [T.inner_map_left, ← symm_apply, ← comp_apply]
          _ ≤ ‖(x : E)‖ * ‖(T.symm.comp T) x‖ := norm_inner_le E
          _ ≤ (C * ‖T x‖) * ‖(T.symm.comp T) x‖ := by gcongr; exact hbound_T x
          _ = C * ‖T x‖ * ‖(T.symm.comp T) x‖ := by ring
      have hTx_le : ‖T x‖ ≤ C * ‖(T.symm.comp T) x‖ := by nlinarith
      calc ‖(x : E)‖
          ≤ C * ‖T x‖ := hbound_T x
        _ ≤ C * (C * ‖(T.symm.comp T) x‖) := by gcongr
        _ = C ^ 2 * ‖(T.symm.comp T) x‖ := by ring
  let S_M : M →L[ℂ] E := (T.symm.comp T).toContinuousLinearMap.comp M.subtypeL
  have hanti : AntilipschitzWith ⟨C ^ 2, by positivity⟩ S_M :=
    AddMonoidHomClass.antilipschitz_of_bound S_M fun x ↦ hbound_TT x
  have himg_closed : IsClosed (Set.range S_M) :=
    hanti.isClosed_range S_M.uniformContinuous
  have himg_eq : Set.range S_M = (T.symm.comp T) '' (M : Set E) := by
    ext z
    simp [S_M]
  rw [himg_eq] at himg_closed
  have hsub_range : (range T.symm : Set E) ⊆ (T.symm.comp T) '' (M : Set E) := by
    rintro _ ⟨y, rfl⟩
    exact himg_closed.closure_eq ▸ symm_apply_mem_closure_image_symm_comp_self T y
  have hsub_M : (M : Set E) ⊆ (T.symm.comp T) '' (M : Set E) :=
    closure_minimal hsub_range himg_closed
  have hM_eq_range : range T.symm = M := by
    refine le_antisymm (range T.symm).le_topologicalClosure fun z hz ↦ ?_
    obtain ⟨m, -, rfl⟩ := hsub_M hz
    exact ⟨T m, rfl⟩
  have hclosed_symm : IsClosed (range T.symm : Set E) := hM_eq_range.symm ▸ hM_closed
  refine ⟨hclosed_symm, isOrthogonallyComplemented_iff_forall_exists_add.mpr fun z ↦ ?_⟩
  have hTTz : (T.symm.comp T) z ∈ (M : Set E) :=
    (range T.symm).le_topologicalClosure ⟨T z, rfl⟩
  obtain ⟨m, hmM, hm_eq⟩ := hsub_M hTTz
  have hm_range : m ∈ range T.symm := hM_eq_range.symm ▸ hmM
  have hzn_ker : z - m ∈ ker T := by
    rw [← ker_symm_comp_self T, mem_ker, map_sub, hm_eq, sub_self]
  rw [ker_eq_orthogonal_range_symm T] at hzn_ker
  exact ⟨m, hm_range, z - m, hzn_ker, add_sub_cancel m z⟩

/-- If `T : AdjointableMap A E F` between complete Hilbert `C*`-modules has closed range, then its
adjoint `T.symm` also has closed range. -/
theorem isClosed_range_symm_of_isClosed_range {T : _root_.CStarModule.AdjointableMap A E F}
    (hT : IsClosed (range T : Set F)) : IsClosed (range T.symm : Set E) :=
  (isClosed_and_complemented_range_symm_of_isClosed_range hT).1

/-- Lance's closed-range equivalence: for any adjointable operator `T : AdjointableMap A E F`
between complete Hilbert `C*`-modules, `T` has closed range if and only if its adjoint `T.symm` has
closed range. -/
theorem isClosed_range_iff_isClosed_range_symm (T : _root_.CStarModule.AdjointableMap A E F) :
    IsClosed (range T : Set F) ↔ IsClosed (range T.symm : Set E) :=
  ⟨isClosed_range_symm_of_isClosed_range, fun h ↦ by
    simpa using isClosed_range_symm_of_isClosed_range h⟩

/-- Lance's closed-range complementation for the adjoint: if `T : AdjointableMap A E F` between
complete Hilbert `C*`-modules has closed range, then `range T.symm` is orthogonally complemented in
`E`. -/
theorem isOrthogonallyComplemented_range_symm_of_isClosed_range
    {T : _root_.CStarModule.AdjointableMap A E F}
    (hT : IsClosed (range T : Set F)) : IsOrthogonallyComplemented A (range T.symm) :=
  (isClosed_and_complemented_range_symm_of_isClosed_range hT).2

/-- Lance's closed-range complementation: if `T : AdjointableMap A E F` between complete Hilbert
`C*`-modules has closed range, then `range T` is orthogonally complemented in `F`. -/
theorem isOrthogonallyComplemented_range_of_isClosed_range
    {T : _root_.CStarModule.AdjointableMap A E F}
    (hT : IsClosed (range T : Set F)) : IsOrthogonallyComplemented A (range T) := by
  simpa using isOrthogonallyComplemented_range_symm_of_isClosed_range
    (isClosed_range_symm_of_isClosed_range hT)

/-- On complete Hilbert `C*`-modules, `range T` is closed if and only if `range T` is orthogonally
complemented. -/
theorem isClosed_range_iff_isOrthogonallyComplemented_range
    (T : _root_.CStarModule.AdjointableMap A E F) :
    IsClosed (range T : Set F) ↔ IsOrthogonallyComplemented A (range T) :=
  ⟨isOrthogonallyComplemented_range_of_isClosed_range, IsOrthogonallyComplemented.isClosed⟩

/-- Lance's range-kernel duality: if `T : AdjointableMap A E F` between complete Hilbert
`C*`-modules has closed range, then `range T = orthogonal A (ker T.symm : Set F)`. -/
theorem range_eq_orthogonal_ker_symm_of_isClosed_range
    {T : _root_.CStarModule.AdjointableMap A E F}
    (hT : IsClosed (range T : Set F)) :
    range T = orthogonal A (ker T.symm : Set F) := by
  rw [orthogonal_ker_symm_eq_double_orthogonal_range T]
  exact (isOrthogonallyComplemented_range_of_isClosed_range hT).double_orthogonal_eq

/-- Lance's adjoint range-kernel duality: if `T : AdjointableMap A E F` between complete Hilbert
`C*`-modules has closed range, then `range T.symm = orthogonal A (ker T : Set E)`. -/
theorem range_symm_eq_orthogonal_ker_of_isClosed_range
    {T : _root_.CStarModule.AdjointableMap A E F}
    (hT : IsClosed (range T : Set F)) :
    range T.symm = orthogonal A (ker T : Set E) := by
  simpa using range_eq_orthogonal_ker_symm_of_isClosed_range
    (isClosed_range_symm_of_isClosed_range hT)

end LanceClosedRange

end AdjointableMap

/-! ### Specializations to `AdjointableEnd A E` (`1`, `*`, `^`, and `star`) -/

namespace AdjointableEnd

section EndKerRange
open _root_.CStarModule.AdjointableMap
variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]

@[simp, grind =] lemma ker_one :
    AdjointableMap.ker (1 : AdjointableEnd A E) = ⊥ := AdjointableMap.ker_id

@[simp, grind =] lemma range_one :
    AdjointableMap.range (1 : AdjointableEnd A E) = ⊤ := AdjointableMap.range_id

/-- Monotonicity of kernels under multiplication in `AdjointableEnd A E`:
`ker S ≤ ker (T * S)`. -/
lemma ker_mul_le (T S : AdjointableEnd A E) :
    AdjointableMap.ker S ≤ AdjointableMap.ker (T * S) :=
  AdjointableMap.ker_comp_le T S

/-- Containment of ranges under multiplication in `AdjointableEnd A E`:
`range (T * S) ≤ range T`. -/
lemma range_mul_le (T S : AdjointableEnd A E) :
    AdjointableMap.range (T * S) ≤ AdjointableMap.range T :=
  AdjointableMap.range_comp_le T S

/-- For every nonzero natural exponent `n ≠ 0`, `ker T ≤ ker (T ^ n)`. -/
theorem ker_le_ker_pow (T : AdjointableEnd A E) {n : ℕ} (hn : n ≠ 0) :
    AdjointableMap.ker T ≤ AdjointableMap.ker (T ^ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [pow_succ]
  exact ker_mul_le (T ^ k) T

/-- For every nonzero natural exponent `n ≠ 0`, `range (T ^ n) ≤ range T`. -/
theorem range_pow_le (T : AdjointableEnd A E) {n : ℕ} (hn : n ≠ 0) :
    AdjointableMap.range (T ^ n) ≤ AdjointableMap.range T := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [pow_succ']
  exact range_mul_le T (T ^ k)

/-- Kernel identity `ker (star T * T) = ker T` on `AdjointableEnd A E`. -/
@[simp, grind =] lemma ker_star_mul_self (T : AdjointableEnd A E) :
    AdjointableMap.ker (star T * T) = AdjointableMap.ker T :=
  AdjointableMap.ker_symm_comp_self T

/-- Kernel identity `ker (T * star T) = ker (star T)` on `AdjointableEnd A E`. -/
@[simp, grind =] lemma ker_mul_star_self (T : AdjointableEnd A E) :
    AdjointableMap.ker (T * star T) = AdjointableMap.ker (star T) :=
  AdjointableMap.ker_symm_comp_self T.symm

/-- Kernel-range orthogonality `ker (star T) = orthogonal A (range T : Set E)` on
`AdjointableEnd A E`. -/
theorem ker_star_eq_orthogonal_range (T : AdjointableEnd A E) :
    AdjointableMap.ker (star T) = orthogonal A (AdjointableMap.range T : Set E) :=
  AdjointableMap.ker_symm_eq_orthogonal_range T

/-- Symmetric kernel-range orthogonality `ker T = orthogonal A (range (star T) : Set E)` on
`AdjointableEnd A E`. -/
theorem ker_eq_orthogonal_range_star (T : AdjointableEnd A E) :
    AdjointableMap.ker T = orthogonal A (AdjointableMap.range (star T) : Set E) :=
  AdjointableMap.ker_eq_orthogonal_range_symm T

/-- Double-complement identity `orthogonal A (ker (star T) : Set E) = (range T)ᗮᗮ` on
`AdjointableEnd A E`. -/
theorem orthogonal_ker_star_eq_double_orthogonal_range (T : AdjointableEnd A E) :
    orthogonal A (AdjointableMap.ker (star T) : Set E) =
      orthogonal A (orthogonal A (AdjointableMap.range T : Set E) : Set E) :=
  AdjointableMap.orthogonal_ker_symm_eq_double_orthogonal_range T

/-- Inclusion `(range T).topologicalClosure ≤ orthogonal A (ker (star T) : Set E)` on
`AdjointableEnd A E`. -/
theorem topologicalClosure_range_le_orthogonal_ker_star [StarOrderedRing A]
    (T : AdjointableEnd A E) :
    (AdjointableMap.range T).topologicalClosure ≤
      orthogonal A (AdjointableMap.ker (star T) : Set E) :=
  AdjointableMap.topologicalClosure_range_le_orthogonal_ker_symm T

end EndKerRange

section EndClosedRange
variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E] [CompleteSpace E]

/-- On a complete Hilbert `C*`-module, `star T` has closed range if and only if `T` has closed
range. -/
theorem isClosed_range_star_iff (T : AdjointableEnd A E) :
    IsClosed (AdjointableMap.range (star T) : Set E) ↔
      IsClosed (AdjointableMap.range T : Set E) :=
  (AdjointableMap.isClosed_range_iff_isClosed_range_symm T).symm

/-- If `T : AdjointableEnd A E` has closed range on a complete Hilbert `C*`-module, then
`range (star T)` is orthogonally complemented. -/
theorem isOrthogonallyComplemented_range_star_of_isClosed_range {T : AdjointableEnd A E}
    (hT : IsClosed (AdjointableMap.range T : Set E)) :
    IsOrthogonallyComplemented A (AdjointableMap.range (star T)) :=
  AdjointableMap.isOrthogonallyComplemented_range_symm_of_isClosed_range hT

/-- If `T : AdjointableEnd A E` has closed range on a complete Hilbert `C*`-module, then
`range T = orthogonal A (ker (star T) : Set E)`. -/
theorem range_eq_orthogonal_ker_star_of_isClosed_range {T : AdjointableEnd A E}
    (hT : IsClosed (AdjointableMap.range T : Set E)) :
    AdjointableMap.range T = orthogonal A (AdjointableMap.ker (star T) : Set E) :=
  AdjointableMap.range_eq_orthogonal_ker_symm_of_isClosed_range hT

/-- If `T : AdjointableEnd A E` has closed range on a complete Hilbert `C*`-module, then
`range (star T) = orthogonal A (ker T : Set E)`. -/
theorem range_star_eq_orthogonal_ker_of_isClosed_range {T : AdjointableEnd A E}
    (hT : IsClosed (AdjointableMap.range T : Set E)) :
    AdjointableMap.range (star T) = orthogonal A (AdjointableMap.ker T : Set E) :=
  AdjointableMap.range_symm_eq_orthogonal_ker_of_isClosed_range hT

end EndClosedRange

end AdjointableEnd

end PaperLib.CStarModule
