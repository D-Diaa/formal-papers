module

public import PaperLib.Statistics.Depth.HalfspaceDepth.Defs
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Flag Halfspaces and the Pokorný–Laketa–Nagy Minimization Theorem

This module develops the theory of flag halfspaces in finite-dimensional real inner product
spaces and proves the Pokorný–Laketa–Nagy (2022) minimization theorem showing that Tukey's
halfspace depth is always attained by a flag halfspace:

1. **Orthonormal-basis and geometric flag halfspaces
   (`PaperLib.ProbabilityTheory.flagHalfspaceOfBasis`,
   `PaperLib.ProbabilityTheory.IsFlagHalfspaceAt`)**: coordinate representation via an orthonormal
   basis and intrinsic geometric representation via complete flags of affine subspaces and relative
   interiors of closed halfspaces, together with their equivalence
   `PaperLib.ProbabilityTheory.isFlagHalfspaceAt_iff_exists_orthonormalBasis`.
2. **Basic geometric, measurability, and translation API**: self-containment, nonemptiness, Borel
   measurability, inclusion in a boundary-containing closed halfspace, and translation covariance.
3. **Shift, open-slab, and open-segment lemmas**: nested translation containment
   `PaperLib.ProbabilityTheory.vadd_flagHalfspace_subset_sdiff`, relative unit outer normals and
   open-slab containment
   `PaperLib.ProbabilityTheory.exists_openSlab_subset_sdiff_vadd_flagHalfspace`, and open-segment
   endpoint dichotomy
   `PaperLib.ProbabilityTheory.exists_unique_mem_flagHalfspace_sdiff_of_mem_openSegment`.
4. **Pokorný–Laketa–Nagy minimization theorem
   (`PaperLib.ProbabilityTheory.IsMinimizingFlagHalfspace`,
   `PaperLib.ProbabilityTheory.halfspaceDepth_le_measureReal_of_isFlagHalfspaceAt`,
   `PaperLib.ProbabilityTheory.exists_isMinimizingFlagHalfspace`,
   `PaperLib.ProbabilityTheory.halfspaceDepth_eq_sInf_flagHalfspace`)**: lower bound via polynomial
   normal perturbations and Dominated Convergence, existence of a minimizing flag halfspace via
   inductive orthogonal-projection compactness extraction, and infimum/minimum equality.
5. **Planar examples (`EuclideanSpace ℝ (Fin 2)`)**: explicit minimizing flag halfspace examples
   for `Measure.dirac 0`.

## Main declarations

* `PaperLib.ProbabilityTheory.flagHalfspaceOfBasis`,
  `PaperLib.ProbabilityTheory.flagHalfspaceOfBasis_def`,
  `PaperLib.ProbabilityTheory.mem_flagHalfspaceOfBasis_iff`,
  `PaperLib.ProbabilityTheory.self_mem_flagHalfspaceOfBasis`.
* `PaperLib.ProbabilityTheory.IsFlagHalfspaceAt`,
  `PaperLib.ProbabilityTheory.isFlagHalfspaceAt_def`,
  `PaperLib.ProbabilityTheory.isFlagHalfspaceAt_iff`,
  `PaperLib.ProbabilityTheory.isFlagHalfspaceAt_flagHalfspaceOfBasis`,
  `PaperLib.ProbabilityTheory.isFlagHalfspaceAt_iff_exists_orthonormalBasis`.
* `PaperLib.ProbabilityTheory.mem_self_of_isFlagHalfspaceAt`,
  `PaperLib.ProbabilityTheory.IsFlagHalfspaceAt.nonempty`,
  `PaperLib.ProbabilityTheory.IsFlagHalfspaceAt.measurableSet`,
  `PaperLib.ProbabilityTheory.IsFlagHalfspaceAt.subset_closedHalfspace`,
  `PaperLib.ProbabilityTheory.IsFlagHalfspaceAt.vadd`.
* `PaperLib.ProbabilityTheory.vadd_flagHalfspace_subset_sdiff`,
  `PaperLib.ProbabilityTheory.exists_relOuterNormal_openSlab_of_basis`,
  `PaperLib.ProbabilityTheory.exists_openSlab_subset_sdiff_vadd_flagHalfspace`,
  `PaperLib.ProbabilityTheory.exists_unique_mem_flagHalfspace_sdiff_of_mem_openSegment`.
* `PaperLib.ProbabilityTheory.IsMinimizingFlagHalfspace`,
  `PaperLib.ProbabilityTheory.isMinimizingFlagHalfspace_def`,
  `PaperLib.ProbabilityTheory.isMinimizingFlagHalfspace_iff`,
  `PaperLib.ProbabilityTheory.halfspaceDepth_le_measureReal_of_isFlagHalfspaceAt`,
  `PaperLib.ProbabilityTheory.exists_isMinimizingFlagHalfspace`,
  `PaperLib.ProbabilityTheory.halfspaceDepth_eq_sInf_flagHalfspace`.
* `PaperLib.ProbabilityTheory.isMinimizingFlagHalfspace_dirac_zero`,
  `PaperLib.ProbabilityTheory.isMinimizingFlagHalfspace_dirac_zero_single`.
-/

public section

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Orthonormal-Basis and Geometric Flag Halfspaces -/

section FlagDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The flag halfspace centered at `x : E` determined by an orthonormal basis
`b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E`, defined as `{x}` together with the
lexicographically first strictly negative slices along `b 0, b 1, ...`. -/
@[expose] def flagHalfspaceOfBasis (x : E)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) : Set E :=
  insert x (⋃ k : Fin (Module.finrank ℝ E),
    {y : E | (∀ j : Fin (Module.finrank ℝ E), j < k → ⟪y - x, b j⟫_ℝ = 0) ∧
      ⟪y - x, b k⟫_ℝ < 0})

/-- Definitional characterization of `flagHalfspaceOfBasis`. -/
theorem flagHalfspaceOfBasis_def (x : E)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) :
    flagHalfspaceOfBasis x b =
      insert x (⋃ k : Fin (Module.finrank ℝ E),
        {y : E | (∀ j : Fin (Module.finrank ℝ E), j < k → ⟪y - x, b j⟫_ℝ = 0) ∧
          ⟪y - x, b k⟫_ℝ < 0}) :=
  rfl

/-- Membership characterization for `flagHalfspaceOfBasis`. -/
@[grind =]
theorem mem_flagHalfspaceOfBasis_iff {x y : E}
    {b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E} :
    y ∈ flagHalfspaceOfBasis x b ↔
      y = x ∨ ∃ k : Fin (Module.finrank ℝ E),
        (∀ j : Fin (Module.finrank ℝ E), j < k → ⟪y - x, b j⟫_ℝ = 0) ∧
          ⟪y - x, b k⟫_ℝ < 0 := by
  simp [flagHalfspaceOfBasis]

/-- Every basis-defined flag halfspace centered at `x` contains `x`. -/
theorem self_mem_flagHalfspaceOfBasis (x : E)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) :
    x ∈ flagHalfspaceOfBasis x b :=
  Set.mem_insert x _

/-- Geometric predicate expressing that `F : Set E` is a flag halfspace centered at `x : E`:
there exist a decreasing flag of affine subspaces `A 0, ..., A d` from `⊤` down to `{x}` and
closed convex halfspaces `H k ⊆ A k.castSucc` whose relative frontiers are `A k.succ` (containing
`x`) such that `F = {x} ∪ ⋃ k, intrinsicInterior ℝ (H k)`. -/
@[expose] def IsFlagHalfspaceAt (x : E) (F : Set E) : Prop :=
  ∃ (A : Fin (Module.finrank ℝ E + 1) → AffineSubspace ℝ E)
    (H : Fin (Module.finrank ℝ E) → Set E),
    A 0 = ⊤ ∧
    A ⟨Module.finrank ℝ E, Nat.lt_succ_self _⟩ = AffineSubspace.mk' x ⊥ ∧
    (∀ k : Fin (Module.finrank ℝ E),
      Module.finrank ℝ (A k.castSucc).direction = Module.finrank ℝ E - k) ∧
    (∀ k : Fin (Module.finrank ℝ E), H k ⊆ (A k.castSucc : Set E)) ∧
    (∀ k : Fin (Module.finrank ℝ E), Convex ℝ (H k)) ∧
    (∀ k : Fin (Module.finrank ℝ E), IsClosed (H k)) ∧
    (∀ k : Fin (Module.finrank ℝ E), H k ≠ (A k.castSucc : Set E)) ∧
    (∀ k : Fin (Module.finrank ℝ E), x ∈ intrinsicFrontier ℝ (H k)) ∧
    (∀ k : Fin (Module.finrank ℝ E), (A k.succ : Set E) = intrinsicFrontier ℝ (H k)) ∧
    F = insert x (⋃ k : Fin (Module.finrank ℝ E), intrinsicInterior ℝ (H k))

/-- Definitional characterization of `IsFlagHalfspaceAt`. -/
theorem isFlagHalfspaceAt_def (x : E) (F : Set E) :
    IsFlagHalfspaceAt x F ↔
      ∃ (A : Fin (Module.finrank ℝ E + 1) → AffineSubspace ℝ E)
        (H : Fin (Module.finrank ℝ E) → Set E),
        A 0 = ⊤ ∧
        A ⟨Module.finrank ℝ E, Nat.lt_succ_self _⟩ = AffineSubspace.mk' x ⊥ ∧
        (∀ k : Fin (Module.finrank ℝ E),
          Module.finrank ℝ (A k.castSucc).direction = Module.finrank ℝ E - k) ∧
        (∀ k : Fin (Module.finrank ℝ E), H k ⊆ (A k.castSucc : Set E)) ∧
        (∀ k : Fin (Module.finrank ℝ E), Convex ℝ (H k)) ∧
        (∀ k : Fin (Module.finrank ℝ E), IsClosed (H k)) ∧
        (∀ k : Fin (Module.finrank ℝ E), H k ≠ (A k.castSucc : Set E)) ∧
        (∀ k : Fin (Module.finrank ℝ E), x ∈ intrinsicFrontier ℝ (H k)) ∧
        (∀ k : Fin (Module.finrank ℝ E), (A k.succ : Set E) = intrinsicFrontier ℝ (H k)) ∧
        F = insert x (⋃ k : Fin (Module.finrank ℝ E), intrinsicInterior ℝ (H k)) :=
  Iff.rfl

/-- Grind characterization of `IsFlagHalfspaceAt`. -/
@[grind =]
theorem isFlagHalfspaceAt_iff {x : E} {F : Set E} :
    IsFlagHalfspaceAt x F ↔
      ∃ (A : Fin (Module.finrank ℝ E + 1) → AffineSubspace ℝ E)
        (H : Fin (Module.finrank ℝ E) → Set E),
        A 0 = ⊤ ∧
        A ⟨Module.finrank ℝ E, Nat.lt_succ_self _⟩ = AffineSubspace.mk' x ⊥ ∧
        (∀ k : Fin (Module.finrank ℝ E),
          Module.finrank ℝ (A k.castSucc).direction = Module.finrank ℝ E - k) ∧
        (∀ k : Fin (Module.finrank ℝ E), H k ⊆ (A k.castSucc : Set E)) ∧
        (∀ k : Fin (Module.finrank ℝ E), Convex ℝ (H k)) ∧
        (∀ k : Fin (Module.finrank ℝ E), IsClosed (H k)) ∧
        (∀ k : Fin (Module.finrank ℝ E), H k ≠ (A k.castSucc : Set E)) ∧
        (∀ k : Fin (Module.finrank ℝ E), x ∈ intrinsicFrontier ℝ (H k)) ∧
        (∀ k : Fin (Module.finrank ℝ E), (A k.succ : Set E) = intrinsicFrontier ℝ (H k)) ∧
        F = insert x (⋃ k : Fin (Module.finrank ℝ E), intrinsicInterior ℝ (H k)) :=
  Iff.rfl

end FlagDefs

/-! ### 2. Equivalence of Geometric and Orthonormal-Basis Descriptions -/

section Equivalence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma eq_zero_of_forall_inner_eq_zero {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ E) {z : E} (hz : ∀ j : Fin d, ⟪z, b j⟫_ℝ = 0) : z = 0 := by
  apply b.repr.injective; ext j
  rw [b.repr_apply_apply, map_zero, PiLp.zero_apply, real_inner_comm]; exact hz j

private lemma mem_orthogonal_span_image_iff {ι : Type*} (b : ι → E) (s : Set ι) (w : E) :
    w ∈ (Submodule.span ℝ (b '' s))ᗮ ↔ ∀ j ∈ s, ⟪w, b j⟫_ℝ = 0 := by
  rw [Submodule.mem_orthogonal]
  refine ⟨fun hw j hj ↦ (real_inner_comm _ _).trans (hw (b j) (Submodule.subset_span ⟨j, hj, rfl⟩)),
    fun hw u hu ↦ ?_⟩
  have hle : Submodule.span ℝ (b '' s) ≤ (Submodule.span ℝ {w})ᗮ := Submodule.span_le.mpr
    (by rintro _ ⟨j, hj, rfl⟩
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
          ((real_inner_comm _ _).trans (hw j hj)))
  rw [real_inner_comm]; exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hle hu)

private lemma antitone_of_succ_le {α : Type*} [Preorder α] {n : ℕ}
    (f : Fin (n + 1) → α) (h : ∀ k : Fin n, f k.succ ≤ f k.castSucc) : Antitone f := by
  intro i j hij; obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hij)
  have haux : ∀ d : ℕ, ∀ i₀ : Fin (n + 1), (hbound : i₀.val + d < n + 1) →
      f ⟨i₀.val + d, hbound⟩ ≤ f i₀ := by
    intro d; induction d with
    | zero => intro i₀ hbound; exact le_of_eq (congrArg f (Fin.ext (Nat.add_zero _)))
    | succ d ih =>
      intro i₀ hbound; have h1 : i₀.val + d < n := by omega
      let k : Fin n := ⟨i₀.val + d, h1⟩
      rw [(Fin.ext (by simp [k, Nat.add_assoc]) :
        (⟨i₀.val + (d + 1), hbound⟩ : Fin (n + 1)) = k.succ)]
      exact (h k).trans ((Fin.ext rfl : k.castSucc = ⟨i₀.val + d, Nat.lt_succ_of_lt h1⟩) ▸
        ih i₀ (Nat.lt_succ_of_lt h1))
  exact (Fin.ext hm : j = ⟨i.val + m, hm ▸ j.isLt⟩) ▸ haux m i (hm ▸ j.isLt)

private lemma convex_halfspace_le (x u : E) : Convex ℝ {y : E | ⟪y - x, u⟫_ℝ ≤ 0} := by
  intro y₁ hy₁ y₂ hy₂ a₁ a₂ ha₁ ha₂ hab; simp only [Set.mem_ofPred_eq] at hy₁ hy₂ ⊢
  have hsplit : a₁ • y₁ + a₂ • y₂ - x = a₁ • (y₁ - x) + a₂ • (y₂ - x) := by
    calc a₁ • y₁ + a₂ • y₂ - x = a₁ • y₁ + a₂ • y₂ - (a₁ + a₂) • x := by rw [hab, one_smul]
      _ = a₁ • (y₁ - x) + a₂ • (y₂ - x) := by simp only [add_smul, smul_sub]; abel
  rw [hsplit, inner_add_left, real_inner_smul_left, real_inner_smul_left]; nlinarith

private lemma add_half_smul_mem_slice {x z bk : E} {A₀ : AffineSubspace ℝ E}
    (hx : x ∈ (A₀ : Set E)) (hz : z ∈ (A₀ : Set E)) (hbk_V : bk ∈ A₀.direction)
    (hbk_norm : ‖bk‖ = 1) (hz_bk : ⟪z - x, bk⟫_ℝ = 0) {r : ℝ} (hr : 0 < r) :
    z + (r / 2) • bk ∈ (A₀ : Set E) ∧ 0 < ⟪(z + (r / 2) • bk) - x, bk⟫_ℝ := by
  refine ⟨?_, ?_⟩
  · rw [SetLike.mem_coe, ← AffineSubspace.vsub_right_mem_direction_iff_mem hx, vsub_eq_sub,
      add_sub_right_comm z _ x]
    exact A₀.direction.add_mem ((AffineSubspace.vsub_right_mem_direction_iff_mem hx z).mpr hz)
      (A₀.direction.smul_mem _ hbk_V)
  · rw [add_sub_right_comm z _ x, inner_add_left, hz_bk, zero_add, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hbk_norm, one_pow, mul_one]; exact half_pos hr

private lemma measurableSet_flag_slice [MeasurableSpace E] [BorelSpace E] {d : ℕ}
    (x : E) (b : Fin d → E) (k : Fin d) :
    MeasurableSet {y : E | (∀ j : Fin d, j < k → ⟪y - x, b j⟫_ℝ = 0) ∧ ⟪y - x, b k⟫_ℝ < 0} := by
  rw [show {y : E | (∀ j : Fin d, j < k → ⟪y - x, b j⟫_ℝ = 0) ∧ ⟪y - x, b k⟫_ℝ < 0} =
      (⋂ j : {j : Fin d // j < k}, {y : E | ⟪y - x, b j.1⟫_ℝ = 0}) ∩
        {y : E | ⟪y - x, b k⟫_ℝ < 0} by ext y; simp]
  exact (MeasurableSet.iInter fun j ↦
    (isClosed_eq ((continuous_id.sub continuous_const).inner continuous_const)
      continuous_const).measurableSet).inter
    (isOpen_lt ((continuous_id.sub continuous_const).inner continuous_const)
      continuous_const).measurableSet

private lemma mem_convex_slice_of_div {Hset : Set E} {A₀ A₁ : AffineSubspace ℝ E}
    {x v y₁ z₀ : E} (hx1 : x ∈ (A₁ : Set E)) (hx0 : x ∈ (A₀ : Set E))
    (h1subH : (A₁ : Set E) ⊆ Hset) (hHconv : Convex ℝ Hset)
    (hdecomp : ∀ u ∈ A₀.direction, u - ⟪u, v⟫_ℝ • v ∈ A₁.direction)
    (hy₁H : y₁ ∈ Hset) (hy₁0 : y₁ ∈ (A₀ : Set E)) (hz₀0 : z₀ ∈ (A₀ : Set E))
    (hθ_pos : 0 < ⟪z₀ - x, v⟫_ℝ / ⟪y₁ - x, v⟫_ℝ)
    (hθ_lt : ⟪z₀ - x, v⟫_ℝ / ⟪y₁ - x, v⟫_ℝ < 1) : z₀ ∈ Hset := by
  set t₁ : ℝ := ⟪y₁ - x, v⟫_ℝ; set s : ℝ := ⟪z₀ - x, v⟫_ℝ; set θ : ℝ := s / t₁
  have ht₁_ne : t₁ ≠ 0 := fun ht₁ ↦ by simp [θ, ht₁] at hθ_pos
  have hw₁ := hdecomp _ ((AffineSubspace.vsub_right_mem_direction_iff_mem hx0 y₁).mpr hy₁0)
  have hw := hdecomp _ ((AffineSubspace.vsub_right_mem_direction_iff_mem hx0 z₀).mpr hz₀0)
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt
  let p : E := ((1 - θ)⁻¹ • ((z₀ - x - s • v) - θ • (y₁ - x - t₁ • v))) +ᵥ x
  have hp_mem : p ∈ Hset := h1subH (by
    rw [SetLike.mem_coe, ← AffineSubspace.vsub_right_mem_direction_iff_mem hx1, vadd_vsub]
    exact A₁.direction.smul_mem _ (A₁.direction.sub_mem hw (A₁.direction.smul_mem _ hw₁)))
  have hz_comb : (1 - θ) • p + θ • y₁ = z₀ := by
    have hθt₁ : θ * t₁ = s := div_mul_cancel₀ s ht₁_ne
    simp only [p, vadd_eq_add, smul_add, smul_smul, mul_inv_cancel₀ (ne_of_gt h1θ_pos), one_smul]
    calc (z₀ - x - s • v - θ • (y₁ - x - t₁ • v)) + (1 - θ) • x + θ • y₁
        = z₀ - x - s • v - θ • y₁ + θ • x + (θ * t₁) • v + (x - θ • x) + θ • y₁ := by
          simp only [smul_sub, sub_smul, one_smul, smul_smul]; abel
      _ = z₀ := by rw [hθt₁]; abel
  rw [← hz_comb]; exact hHconv hp_mem hy₁H (le_of_lt h1θ_pos) (le_of_lt hθ_pos) (sub_add_cancel 1 θ)

private lemma halfspace_slice_eq_of_intrinsicFrontier {Hset : Set E}
    {A₀ A₁ : AffineSubspace ℝ E} {x v : E}
    (hspan : affineSpan ℝ Hset = A₀) (hHsub : Hset ⊆ (A₀ : Set E))
    (hHconv : Convex ℝ Hset) (hHclosed : IsClosed Hset)
    (hxfront : x ∈ intrinsicFrontier ℝ Hset)
    (hAfront : (A₁ : Set E) = intrinsicFrontier ℝ Hset)
    (h1sub0 : (A₁ : Set E) ⊆ (A₀ : Set E))
    (hdim : Module.finrank ℝ A₀.direction = Module.finrank ℝ A₁.direction + 1)
    (hv_norm : ‖v‖ = 1) (hvV : v ∈ A₀.direction) (hvW : v ∈ A₁.directionᗮ)
    (hdecomp : ∀ u ∈ A₀.direction, u - ⟪u, v⟫_ℝ • v ∈ A₁.direction) :
    ∃ b : E, ‖b‖ = 1 ∧ b ∈ A₀.direction ∧ b ∈ A₁.directionᗮ ∧
      Hset = {y : E | y ∈ (A₀ : Set E) ∧ ⟪y - x, b⟫_ℝ ≤ 0} := by
  have hx1 : x ∈ (A₁ : Set E) := hAfront ▸ hxfront
  have hx0 : x ∈ (A₀ : Set E) := h1sub0 hx1
  have h1subH : (A₁ : Set E) ⊆ Hset := hAfront ▸ intrinsicFrontier_subset hHclosed
  have hA1_iff : ∀ y ∈ (A₀ : Set E), y ∈ (A₁ : Set E) ↔ ⟪y - x, v⟫_ℝ = 0 := fun y hy0 ↦ by
    rw [SetLike.mem_coe, ← AffineSubspace.vsub_right_mem_direction_iff_mem hx1, vsub_eq_sub]
    refine ⟨fun hyW ↦ hvW (y - x) hyW, fun hinner ↦ ?_⟩
    have hmem := hdecomp (y - x) ((AffineSubspace.vsub_right_mem_direction_iff_mem hx0 y).mpr hy0)
    rwa [hinner, zero_smul, sub_zero] at hmem
  have hnot_both : ¬ ((∃ y₁ ∈ Hset, 0 < ⟪y₁ - x, v⟫_ℝ) ∧
      (∃ y₂ ∈ Hset, ⟪y₂ - x, v⟫_ℝ < 0)) := by
    rintro ⟨⟨y₁, hy₁H, hy₁_pos⟩, ⟨y₂, hy₂H, hy₂_neg⟩⟩
    let x' : affineSpan ℝ Hset := ⟨x, subset_affineSpan ℝ Hset (h1subH hx1)⟩
    let r : ℝ := min ⟪y₁ - x, v⟫_ℝ (-⟪y₂ - x, v⟫_ℝ)
    have hr_pos : 0 < r := lt_min hy₁_pos (neg_pos.mpr hy₂_neg)
    have hball_sub : Metric.ball x' r ⊆ (↑) ⁻¹' Hset := by
      intro z' hz'; change (z' : E) ∈ Hset
      have hz_span : (z' : E) ∈ (A₀ : Set E) := hspan ▸ z'.2
      set s : ℝ := ⟪(z' : E) - x, v⟫_ℝ
      have hs_abs : |s| < r := by
        have hcs := abs_real_inner_le_norm ((z' : E) - x) v; rw [hv_norm, mul_one] at hcs
        exact hcs.trans_lt (by simpa [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, x'] using hz')
      rcases lt_trichotomy s 0 with hs_neg | hs_zero | hs_pos
      · have hs_gt : ⟪y₂ - x, v⟫_ℝ < s := by
          have := neg_lt_of_abs_lt hs_abs; have := min_le_right ⟪y₁ - x, v⟫_ℝ (-⟪y₂ - x, v⟫_ℝ)
          linarith
        exact mem_convex_slice_of_div hx1 hx0 h1subH hHconv hdecomp hy₂H (hHsub hy₂H) hz_span
          (div_pos_of_neg_of_neg hs_neg hy₂_neg) ((div_lt_one_of_neg hy₂_neg).mpr hs_gt)
      · exact h1subH ((hA1_iff (z' : E) hz_span).mpr hs_zero)
      · exact mem_convex_slice_of_div hx1 hx0 h1subH hHconv hdecomp hy₁H (hHsub hy₁H) hz_span
          (div_pos hs_pos hy₁_pos)
          ((div_lt_one hy₁_pos).mpr (lt_of_lt_of_le (lt_of_abs_lt hs_abs) (min_le_left _ _)))
    obtain ⟨y', hy'_front, hy'_eq⟩ := mem_intrinsicFrontier.mp hxfront
    rw [(Subtype.ext hy'_eq : y' = x'), ← closure_sdiff_interior] at hy'_front
    exact hy'_front.2
      (mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨r, hr_pos, hball_sub⟩))
  have hex_ne : ∃ y₀ ∈ Hset, ⟪y₀ - x, v⟫_ℝ ≠ 0 := by
    by_contra hno; push Not at hno
    have hspan_eq : affineSpan ℝ Hset = A₁ :=
      (Set.Subset.antisymm (fun y hy ↦ (hA1_iff y (hHsub hy)).mpr (hno y hy)) h1subH) ▸
        A₁.affineSpan_coe
    rw [hspan] at hspan_eq; rw [hspan_eq] at hdim; omega
  obtain ⟨b, hb_norm, hbV, hbW, hb_or, hH_le, hy₁_neg⟩ :
      ∃ b : E, ‖b‖ = 1 ∧ b ∈ A₀.direction ∧ b ∈ A₁.directionᗮ ∧ (b = v ∨ b = -v) ∧
        (∀ y ∈ Hset, ⟪y - x, b⟫_ℝ ≤ 0) ∧ (∃ y₁ ∈ Hset, ⟪y₁ - x, b⟫_ℝ < 0) := by
    obtain ⟨y₀, hy₀H, hy₀_ne⟩ := hex_ne
    rcases lt_or_gt_of_ne hy₀_ne with hy₀_neg | hy₀_pos
    · refine ⟨v, hv_norm, hvV, hvW, Or.inl rfl, fun y hy ↦ ?_, ⟨y₀, hy₀H, hy₀_neg⟩⟩
      by_contra hgt; push Not at hgt; exact hnot_both ⟨⟨y, hy, hgt⟩, ⟨y₀, hy₀H, hy₀_neg⟩⟩
    · refine ⟨-v, by simp [hv_norm], A₀.direction.neg_mem hvV, A₁.directionᗮ.neg_mem hvW,
        Or.inr rfl, fun y hy ↦ ?_, ⟨y₀, hy₀H, by simpa using hy₀_pos⟩⟩
      rw [inner_neg_right, neg_nonpos]
      by_contra hlt; push Not at hlt; exact hnot_both ⟨⟨y₀, hy₀H, hy₀_pos⟩, ⟨y, hy, hlt⟩⟩
  refine ⟨b, hb_norm, hbV, hbW, Set.Subset.antisymm (fun y hy ↦ ⟨hHsub hy, hH_le y hy⟩) ?_⟩
  intro y ⟨hy0, hyb⟩
  rcases eq_or_lt_of_le hyb with hyb_eq | hyb_neg
  · exact h1subH ((hA1_iff y hy0).mpr
      (by rcases hb_or with rfl | rfl <;> [exact hyb_eq; simpa using hyb_eq]))
  · by_contra hy_notH; obtain ⟨y₁, hy₁H, hy₁_neg⟩ := hy₁_neg
    let γ : ℝ → E := fun s ↦ (1 - s) • y₁ + s • y
    let S : Set ℝ := {s ∈ Set.Icc (0 : ℝ) 1 | γ s ∈ Hset}
    have hS_bdd : BddAbove S := ⟨1, fun _ hs ↦ hs.1.2⟩
    have hS_closed : IsClosed S := isClosed_Icc.inter (hHclosed.preimage
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)))
    set s₀ : ℝ := sSup S
    have hs₀_mem := hS_closed.csSup_mem ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa [γ] using hy₁H⟩ hS_bdd
    have hs₀_lt : s₀ < 1 := lt_of_le_of_ne hs₀_mem.1.2 fun hs1 ↦ by
      have hH : γ s₀ ∈ Hset := hs₀_mem.2; rw [hs1] at hH; exact hy_notH (by simpa [γ] using hH)
    let z : affineSpan ℝ Hset := ⟨γ s₀, subset_affineSpan ℝ Hset hs₀_mem.2⟩
    have hz_front : z ∈ frontier ((↑) ⁻¹' Hset : Set (affineSpan ℝ Hset)) := by
      rw [← closure_sdiff_interior]; refine ⟨subset_closure hs₀_mem.2, ?_⟩
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]; rintro ⟨r, hr_pos, hr_sub⟩
      let δ : ℝ := min (1 - s₀) (r / (2 * (‖y - y₁‖ + 1)))
      have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hs₀_lt) (by positivity)
      have hs₁_notH : γ (s₀ + δ) ∉ Hset := fun hH ↦ by
        have hle := le_csSup hS_bdd ⟨⟨by linarith [hs₀_mem.1.1],
          by linarith [min_le_left (1 - s₀) (r / (2 * (‖y - y₁‖ + 1)))]⟩, hH⟩
        linarith
      have hγ_mem0 : γ (s₀ + δ) ∈ (A₀ : Set E) := by
        rw [show γ (s₀ + δ) = AffineMap.lineMap y₁ y (s₀ + δ)
          by simp [γ, AffineMap.lineMap_apply_module, add_comm]]
        exact AffineMap.lineMap_mem (s₀ + δ) (hHsub hy₁H) hy0
      have hz₁_ball : (⟨γ (s₀ + δ), hspan ▸ hγ_mem0⟩ : affineSpan ℝ Hset) ∈ Metric.ball z r := by
        rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm,
          (by simp only [γ, sub_smul, add_smul, one_smul, smul_sub]; abel :
            γ (s₀ + δ) - γ s₀ = δ • (y - y₁)), norm_smul, Real.norm_of_nonneg (le_of_lt hδ_pos)]
        have hpos1 : 0 < ‖y - y₁‖ + 1 := by positivity
        calc δ * ‖y - y₁‖ ≤ (r / (2 * (‖y - y₁‖ + 1))) * ‖y - y₁‖ :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
          _ = (r / 2) * (‖y - y₁‖ / (‖y - y₁‖ + 1)) := by
              rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring
          _ ≤ (r / 2) * 1 := by gcongr; exact (div_le_one hpos1).mpr (le_of_lt (lt_add_one _))
          _ < r := by linarith
      exact hs₁_notH (hr_sub hz₁_ball)
    have hγs₀_A1 : γ s₀ ∈ (A₁ : Set E) := hAfront ▸ ⟨z, hz_front, rfl⟩
    have hinner_zero : ⟪γ s₀ - x, b⟫_ℝ = 0 :=
      hbW (γ s₀ - x) ((AffineSubspace.vsub_right_mem_direction_iff_mem hx1 (γ s₀)).mpr hγs₀_A1)
    have hinner_neg : ⟪γ s₀ - x, b⟫_ℝ < 0 := by
      rw [(by simp only [γ, sub_smul, one_smul, smul_sub]; abel :
        γ s₀ - x = (1 - s₀) • (y₁ - x) + s₀ • (y - x)),
        inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have h1 := mul_neg_of_pos_of_neg (sub_pos.mpr hs₀_lt) hy₁_neg
      have h2 := mul_nonpos_of_nonneg_of_nonpos hs₀_mem.1.1 (le_of_lt hyb_neg)
      linarith
    linarith

variable [FiniteDimensional ℝ E]

private lemma direction_eq_sup_singleton {W V : Submodule ℝ E} {b : E}
    (hWV : W ≤ V) (hdim : Module.finrank ℝ V = Module.finrank ℝ W + 1)
    (hb_norm : ‖b‖ = 1) (hbV : b ∈ V) (hbW : b ∈ Wᗮ) : W ⊔ Submodule.span ℝ {b} = V := by
  have hle := sup_le hWV (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hbV))
  have hb_ne : b ≠ 0 := norm_ne_zero_iff.mp (by rw [hb_norm]; exact one_ne_zero)
  have hdisj : W ⊓ Submodule.span ℝ {b} = ⊥ := by
    rw [eq_bot_iff]; rintro z ⟨hzW, hzv⟩; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hzv
    have h0 := hbW (c • b) hzW
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hb_norm, one_pow, mul_one] at h0
    simp [h0]
  have hfin := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span ℝ {b})
  rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hb_ne] at hfin
  exact Submodule.eq_of_le_of_finrank_eq hle (hfin.trans hdim.symm)

private lemma affineSpan_eq_of_sub_eq_dir {Hset : Set E} {A₀ A₁ : AffineSubspace ℝ E}
    {x : E} (hx1 : x ∈ (A₁ : Set E)) (h1H : (A₁ : Set E) ⊆ Hset)
    (hH0 : Hset ⊆ (A₀ : Set E)) (hfront_ne : (A₁ : Set E) ≠ Hset)
    (hdim0 : Module.finrank ℝ A₀.direction = Module.finrank ℝ A₁.direction + 1) :
    affineSpan ℝ Hset = A₀ := by
  have hxH : x ∈ Hset := h1H hx1
  have hdir_le1 := AffineSubspace.direction_le
    (SetLike.coe_subset_coe.mp (h1H.trans (subset_affineSpan ℝ Hset)))
  have hdir_le0 := AffineSubspace.direction_le (affineSpan_le.mpr hH0)
  have hdir_ne : (affineSpan ℝ Hset).direction ≠ A₁.direction := fun heq ↦ by
    have hspan_eq : affineSpan ℝ Hset = A₁ := by
      ext y; rw [← AffineSubspace.vsub_right_mem_direction_iff_mem (subset_affineSpan ℝ Hset hxH),
        ← AffineSubspace.vsub_right_mem_direction_iff_mem hx1, heq]
    exact hfront_ne (Set.Subset.antisymm h1H (hspan_eq ▸ subset_affineSpan ℝ Hset))
  have hfin_lt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hdir_le1 (Ne.symm hdir_ne))
  have hfin_le := Submodule.finrank_mono hdir_le0
  have hdir_eq : (affineSpan ℝ Hset).direction = A₀.direction :=
    Submodule.eq_of_le_of_finrank_eq hdir_le0 (by omega)
  ext y; rw [← AffineSubspace.vsub_right_mem_direction_iff_mem (subset_affineSpan ℝ Hset hxH),
    ← AffineSubspace.vsub_right_mem_direction_iff_mem (hH0 hxH), hdir_eq]

private lemma exists_unit_ortho_normal {W V : Submodule ℝ E}
    (hWV : W ≤ V) (hdim : Module.finrank ℝ V = Module.finrank ℝ W + 1) :
    ∃ v : E, ‖v‖ = 1 ∧ v ∈ V ∧ v ∈ Wᗮ ∧ (∀ u ∈ V, u - ⟪u, v⟫_ℝ • v ∈ W) := by
  have hortho_dim : Module.finrank ℝ (Wᗮ ⊓ V : Submodule ℝ E) = 1 := by
    have h := Submodule.finrank_add_inf_finrank_orthogonal hWV; omega
  have hnt : Nontrivial (Wᗮ ⊓ V : Submodule ℝ E) :=
    Module.nontrivial_of_finrank_pos (by rw [hortho_dim]; exact zero_lt_one)
  obtain ⟨w, hw⟩ := exists_ne (0 : (Wᗮ ⊓ V : Submodule ℝ E))
  let v : E := ‖(w : E)‖⁻¹ • (w : E)
  have hv_norm : ‖v‖ = 1 := norm_smul_inv_norm (Subtype.coe_ne_coe.mpr hw)
  have hvV : v ∈ V := V.smul_mem _ w.2.2; have hvW : v ∈ Wᗮ := Wᗮ.smul_mem _ w.2.1
  refine ⟨v, hv_norm, hvV, hvW, fun u hu ↦ ?_⟩
  obtain ⟨w₀, hw₀, z₀, hz₀, hsum⟩ := Submodule.mem_sup.mp
    ((direction_eq_sup_singleton hWV hdim hv_norm hvV hvW) ▸ V.sub_mem hu (V.smul_mem _ hvV))
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz₀
  have hinner : ⟪u - ⟪u, v⟫_ℝ • v, v⟫_ℝ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv_norm, one_pow,
      mul_one, sub_self]
  have hc : c = 0 := by
    have h1 : ⟪w₀ + c • v, v⟫_ℝ = 0 := hsum ▸ hinner
    rwa [inner_add_left, hvW w₀ hw₀, zero_add, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one] at h1
  rw [hc, zero_smul, add_zero] at hsum; rwa [← hsum]

private lemma exists_orthonormalBasis_of_isFlagHalfspaceAt {x : E} {F : Set E}
    (hF : IsFlagHalfspaceAt x F) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E, F = flagHalfspaceOfBasis x b := by
  classical
  obtain ⟨A, H, hA0, hAd, hdim, hHsub, hHconv, hHclosed, _, hxfront, hAfront, rfl⟩ := hF
  have hx_succ : ∀ k : Fin (Module.finrank ℝ E), x ∈ (A k.succ : Set E) :=
    fun k ↦ hAfront k ▸ hxfront k
  have hsucc_sub_H : ∀ k : Fin (Module.finrank ℝ E), (A k.succ : Set E) ⊆ H k :=
    fun k ↦ hAfront k ▸ intrinsicFrontier_subset (hHclosed k)
  have hsucc_le : ∀ k : Fin (Module.finrank ℝ E), A k.succ ≤ A k.castSucc :=
    fun k ↦ SetLike.coe_subset_coe.mp ((hsucc_sub_H k).trans (hHsub k))
  have hA_anti : Antitone A := antitone_of_succ_le A hsucc_le
  have hdim_succ : ∀ k : Fin (Module.finrank ℝ E),
      Module.finrank ℝ (A k.succ).direction = Module.finrank ℝ E - (k.val + 1) := by
    intro k; by_cases hk : k.val + 1 < Module.finrank ℝ E
    · exact (congrArg (fun i : Fin (Module.finrank ℝ E + 1) ↦ Module.finrank ℝ (A i).direction)
        (Fin.ext rfl : k.succ = (⟨k.val + 1, hk⟩ : Fin (Module.finrank ℝ E)).castSucc)).trans
        (hdim ⟨k.val + 1, hk⟩)
    · have hk_eq : k.val + 1 = Module.finrank ℝ E := by omega
      rw [(Fin.ext hk_eq : k.succ = ⟨Module.finrank ℝ E, Nat.lt_succ_self _⟩),
        hAd, AffineSubspace.direction_mk', finrank_bot, hk_eq, Nat.sub_self]
  have hspan_H : ∀ k : Fin (Module.finrank ℝ E), affineSpan ℝ (H k) = A k.castSucc := by
    intro k; have hfront_ne : (A k.succ : Set E) ≠ H k := fun heq ↦ by
      have hspan_eq : affineSpan ℝ (H k) = A k.succ := heq ▸ (A k.succ).affineSpan_coe
      obtain ⟨y', hy'_front, _⟩ := mem_intrinsicFrontier.mp (hxfront k)
      have huniv : ((↑) ⁻¹' H k : Set (affineSpan ℝ (H k))) = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun z ↦ by
          have hz : (z : E) ∈ (affineSpan ℝ (H k) : Set E) := z.2
          have hsub : (affineSpan ℝ (H k) : Set E) = H k := by rw [hspan_eq, heq]
          rw [hsub] at hz; exact hz
      rw [huniv, frontier_univ] at hy'_front; exact hy'_front
    exact affineSpan_eq_of_sub_eq_dir (hx_succ k) (hsucc_sub_H k) (hHsub k) hfront_ne
      (by rw [hdim k, hdim_succ k]; omega)
  have hstep : ∀ k : Fin (Module.finrank ℝ E), ∃ b : E, ‖b‖ = 1 ∧
      b ∈ (A k.castSucc).direction ∧ b ∈ (A k.succ).directionᗮ ∧
      H k = {y : E | y ∈ (A k.castSucc : Set E) ∧ ⟪y - x, b⟫_ℝ ≤ 0} := by
    intro k; have hdim_k : Module.finrank ℝ (A k.castSucc).direction =
        Module.finrank ℝ (A k.succ).direction + 1 := by rw [hdim k, hdim_succ k]; omega
    obtain ⟨v, hv_norm, hvV, hvW, hdecomp⟩ :=
      exists_unit_ortho_normal (AffineSubspace.direction_le (hsucc_le k)) hdim_k
    exact halfspace_slice_eq_of_intrinsicFrontier (hspan_H k) (hHsub k) (hHconv k) (hHclosed k)
      (hxfront k) (hAfront k) (SetLike.coe_subset_coe.mpr (hsucc_le k)) hdim_k
      hv_norm hvV hvW hdecomp
  choose b hb_norm hbV hbW hH_eq using hstep
  have hon : Orthonormal ℝ b := by
    rw [orthonormal_iff_ite]; intro j k; rcases lt_trichotomy j k with hjk | rfl | hkj
    · rw [ite_eq_right (ne_of_lt hjk), real_inner_comm]
      exact hbW j (b k) (AffineSubspace.direction_le
        (hA_anti (Fin.le_iff_val_le_val.mpr (by exact hjk))) (hbV k))
    · rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, hb_norm j, one_pow]
    · rw [ite_eq_right (ne_of_gt hkj)]
      exact hbW k (b j) (AffineSubspace.direction_le
        (hA_anti (Fin.le_iff_val_le_val.mpr (by exact hkj))) (hbV j))
  let bon : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E := OrthonormalBasis.mk hon
    (Eq.ge (Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_eq_card hon.linearIndependent, Fintype.card_fin])))
  have hbon_apply : ∀ k : Fin (Module.finrank ℝ E), bon k = b k :=
    fun k ↦ by simp [bon, OrthonormalBasis.coe_mk]
  have hA_iff : ∀ (k : Fin (Module.finrank ℝ E)) (y : E),
      y ∈ (A k.castSucc : Set E) ↔
        ∀ j : Fin (Module.finrank ℝ E), j < k → ⟪y - x, b j⟫_ℝ = 0 := by
    intro k y
    refine ⟨fun hy j hj ↦ hbW j (y - x) ((AffineSubspace.vsub_right_mem_direction_iff_mem
      (hx_succ j) y).mpr (hA_anti (Fin.le_iff_val_le_val.mpr (by exact hj)) hy)), fun hy ↦ ?_⟩
    suffices haux : ∀ m : ℕ, (hm : m < Module.finrank ℝ E) → ∀ z : E,
        (∀ j : Fin (Module.finrank ℝ E), j.val < m → ⟪z - x, b j⟫_ℝ = 0) →
        z ∈ (A ⟨m, Nat.lt_succ_of_lt hm⟩ : Set E) from haux k.val k.isLt y hy
    intro m; induction m with
    | zero =>
      intro hm z _
      rw [(Fin.ext rfl : (⟨0, Nat.lt_succ_of_lt hm⟩ : Fin (Module.finrank ℝ E + 1)) = 0), hA0]
      trivial
    | succ m ih =>
      intro hm z hz; have hm_lt : m < Module.finrank ℝ E := Nat.lt_of_succ_lt hm
      let m' : Fin (Module.finrank ℝ E) := ⟨m, hm_lt⟩
      have hzm' := ih hm_lt z fun j hj ↦ hz j (Nat.lt_succ_of_lt hj)
      have hz_bm' : ⟪z - x, b m'⟫_ℝ = 0 := hz m' (Nat.lt_succ_self m)
      have hzH : z ∈ H m' := by rw [hH_eq m']; exact ⟨hzm', le_of_eq hz_bm'⟩
      have hz_not_int : z ∉ intrinsicInterior ℝ (H m') := fun hz_int ↦ by
        obtain ⟨w', hw'_int, hw'_eq⟩ := mem_intrinsicInterior.mp hz_int
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hw'_int)
        obtain ⟨hq_mem, _⟩ := add_half_smul_mem_slice (hsucc_le m' (hx_succ m'))
          hzm' (hbV m') (hb_norm m') hz_bm' hr_pos
        have hq'_ball : (⟨z + (r / 2) • b m', (hspan_H m').symm ▸ hq_mem⟩ :
            affineSpan ℝ (H m')) ∈ Metric.ball w' r := by
          rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, hw'_eq, add_sub_cancel_left z _,
            norm_smul, hb_norm m', mul_one, Real.norm_of_nonneg (by positivity)]
          exact half_lt_self hr_pos
        have hqH : z + (r / 2) • b m' ∈ H m' := hr_sub hq'_ball
        rw [hH_eq m'] at hqH; linarith [hqH.2]
      have hz_front : z ∈ intrinsicFrontier ℝ (H m') := by
        rw [← closure_sdiff_intrinsicInterior (H m'), (hHclosed m').closure_eq]
        exact ⟨hzH, hz_not_int⟩
      rw [← hAfront m'] at hz_front
      exact (Fin.ext rfl : m'.succ = ⟨m + 1, Nat.lt_succ_of_lt hm⟩) ▸ hz_front
  refine ⟨bon, ?_⟩; rw [flagHalfspaceOfBasis_def]; congr 1; ext y
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, hbon_apply]; refine exists_congr fun k ↦ ?_
  rw [← closure_sdiff_intrinsicFrontier (H k), (hHclosed k).closure_eq, ← hAfront k, hH_eq k]
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq]; rw [hA_iff k y]; constructor
  · rintro ⟨⟨hyA, hyb⟩, hy_not_succ⟩
    refine ⟨hyA, lt_of_le_of_ne hyb fun heq ↦ hy_not_succ ?_⟩
    have hx_k := hsucc_le k (hx_succ k)
    have hdim_k : Module.finrank ℝ (A k.castSucc).direction =
        Module.finrank ℝ (A k.succ).direction + 1 := by rw [hdim k, hdim_succ k]; omega
    obtain ⟨w₀, hw₀, z₀, hz₀, hsum⟩ := Submodule.mem_sup.mp
      ((direction_eq_sup_singleton (AffineSubspace.direction_le (hsucc_le k))
        hdim_k (hb_norm k) (hbV k) (hbW k)) ▸
        (AffineSubspace.vsub_right_mem_direction_iff_mem hx_k y).mpr ((hA_iff k y).mpr hyA))
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz₀
    have hc : c = 0 := by
      have h1 : ⟪w₀ + c • b k, b k⟫_ℝ = 0 := hsum ▸ heq
      rwa [inner_add_left, hbW k w₀ hw₀, zero_add, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hb_norm k, one_pow, mul_one] at h1
    rw [hc, zero_smul, add_zero] at hsum; change y ∈ (A k.succ : Set E)
    rw [SetLike.mem_coe, ← AffineSubspace.vsub_right_mem_direction_iff_mem (hx_succ k) y, ← hsum]
    exact hw₀
  · rintro ⟨hyA, hyb⟩; refine ⟨⟨hyA, le_of_lt hyb⟩, fun hy_succ ↦ ?_⟩
    have h0 := hbW k (y - x)
      ((AffineSubspace.vsub_right_mem_direction_iff_mem (hx_succ k) y).mpr hy_succ)
    linarith

/-- Every orthonormal-basis flag halfspace `flagHalfspaceOfBasis x b` satisfies
`IsFlagHalfspaceAt`. -/
theorem isFlagHalfspaceAt_flagHalfspaceOfBasis (x : E)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) :
    IsFlagHalfspaceAt x (flagHalfspaceOfBasis x b) := by
  let A : Fin (Module.finrank ℝ E + 1) → AffineSubspace ℝ E :=
    fun i ↦ AffineSubspace.mk' x
      (Submodule.span ℝ (b '' {j : Fin (Module.finrank ℝ E) | j.val < i.val}))ᗮ
  let H : Fin (Module.finrank ℝ E) → Set E :=
    fun k ↦ {y : E | y ∈ (A k.castSucc : Set E) ∧ ⟪y - x, b k⟫_ℝ ≤ 0}
  have hA_mem : ∀ (i : Fin (Module.finrank ℝ E + 1)) (y : E),
      y ∈ (A i : Set E) ↔ ∀ j : Fin (Module.finrank ℝ E), j.val < i.val → ⟪y - x, b j⟫_ℝ = 0 :=
    fun i y ↦ by rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
      mem_orthogonal_span_image_iff]; rfl
  have hA0 : A 0 = ⊤ := by ext y; rw [← SetLike.mem_coe, hA_mem 0 y]; simp
  have hAd : A ⟨Module.finrank ℝ E, Nat.lt_succ_self _⟩ = AffineSubspace.mk' x ⊥ := by
    ext y; rw [← SetLike.mem_coe, hA_mem ⟨Module.finrank ℝ E, Nat.lt_succ_self _⟩ y,
      AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_bot, sub_eq_zero]
    exact ⟨fun hy ↦ sub_eq_zero.mp (eq_zero_of_forall_inner_eq_zero b fun j ↦ hy j j.isLt),
      by rintro rfl j _; simp⟩
  have hdim : ∀ k : Fin (Module.finrank ℝ E),
      Module.finrank ℝ (A k.castSucc).direction = Module.finrank ℝ E - k.val := by
    intro k; rw [AffineSubspace.direction_mk']
    set S : Submodule ℝ E :=
      Submodule.span ℝ (b '' {j : Fin (Module.finrank ℝ E) | j.val < k.val})
    have hsum := Submodule.finrank_add_finrank_orthogonal S
    have hS_dim : Module.finrank ℝ S = k.val := by
      let v : {j : Fin (Module.finrank ℝ E) // j.val < k.val} → E := fun j ↦ b j.1
      have hv_range : Set.range v = b '' {j : Fin (Module.finrank ℝ E) | j.val < k.val} := by
        ext z; simp [v]
      have hv_on : Orthonormal ℝ v := b.orthonormal.comp Subtype.val Subtype.val_injective
      let e : {j : Fin (Module.finrank ℝ E) // j.val < k.val} ≃ Fin k.val :=
        { toFun := fun j ↦ ⟨j.1.val, j.2⟩,
          invFun := fun i ↦ ⟨⟨i.val, lt_trans i.isLt k.isLt⟩, i.isLt⟩,
          left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl), right_inv := fun _ ↦ Fin.ext rfl }
      rw [show S = Submodule.span ℝ (Set.range v) by rw [hv_range],
        finrank_span_eq_card hv_on.linearIndependent, Fintype.card_congr e, Fintype.card_fin]
    change Module.finrank ℝ Sᗮ = Module.finrank ℝ E - k.val; omega
  have hHsub : ∀ k : Fin (Module.finrank ℝ E), H k ⊆ (A k.castSucc : Set E) := fun _ _ hy ↦ hy.1
  have hHconv : ∀ k : Fin (Module.finrank ℝ E), Convex ℝ (H k) := fun k ↦
    (A k.castSucc).convex.inter (convex_halfspace_le x (b k))
  have hHclosed : ∀ k : Fin (Module.finrank ℝ E), IsClosed (H k) := fun k ↦ by
    rw [show H k = (A k.castSucc : Set E) ∩ {y : E | ⟪y - x, b k⟫_ℝ ≤ 0} from rfl]
    exact (A k.castSucc).isClosed_of_finiteDimensional.inter
      (isClosed_le ((continuous_id.sub continuous_const).inner continuous_const) continuous_const)
  have hHne : ∀ k : Fin (Module.finrank ℝ E), H k ≠ (A k.castSucc : Set E) := fun k heq ↦ by
    have hmemA : x + b k ∈ (A k.castSucc : Set E) := (hA_mem k.castSucc _).mpr fun j hj ↦ by
      rw [add_sub_cancel_left]; exact b.orthonormal.inner_eq_zero (ne_of_gt hj)
    have hle : ⟪(x + b k) - x, b k⟫_ℝ ≤ 0 := (heq ▸ hmemA).2
    rw [add_sub_cancel_left, real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one, one_pow] at hle
    linarith
  have hspan_H : ∀ k : Fin (Module.finrank ℝ E), affineSpan ℝ (H k) = A k.castSucc := by
    intro k; apply le_antisymm (affineSpan_le.mpr (hHsub k))
    rw [← SetLike.coe_subset_coe]; intro y hyA
    by_cases hyb : ⟪y - x, b k⟫_ℝ ≤ 0
    · exact subset_affineSpan ℝ (H k) ⟨hyA, hyb⟩
    · push Not at hyb; let y' : E := (2 : ℝ) • x - y
      have hsplit : y' - x = -(y - x) := by simp only [y', two_smul]; abel
      have hy'A : y' ∈ (A k.castSucc : Set E) := (hA_mem k.castSucc _).mpr fun j hj ↦ by
        rw [hsplit, inner_neg_left, (hA_mem k.castSucc y).mp hyA j hj, neg_zero]
      have hy'b : ⟪y' - x, b k⟫_ℝ ≤ 0 := by rw [hsplit, inner_neg_left]; linarith
      have hxH : x ∈ H k := ⟨(hA_mem k.castSucc x).mpr fun _ _ ↦ by simp, by simp⟩
      rw [(by simp only [y', vsub_eq_sub, vadd_eq_add, smul_sub, two_smul]; abel :
        y = (2 : ℝ) • (x -ᵥ y') +ᵥ y')]
      exact (affineSpan ℝ (H k)).smul_vsub_vadd_mem (2 : ℝ)
        (subset_affineSpan ℝ (H k) hxH) (subset_affineSpan ℝ (H k) ⟨hy'A, hy'b⟩)
        (subset_affineSpan ℝ (H k) ⟨hy'A, hy'b⟩)
  have hAfront :
      ∀ k : Fin (Module.finrank ℝ E), (A k.succ : Set E) = intrinsicFrontier ℝ (H k) := by
    intro k; apply Set.Subset.antisymm
    · intro z hz_succ
      have hz_cast : z ∈ (A k.castSucc : Set E) :=
        (hA_mem k.castSucc z).mpr fun j hj ↦ (hA_mem k.succ z).mp hz_succ j (Nat.lt_succ_of_lt hj)
      have hz_bk : ⟪z - x, b k⟫_ℝ = 0 := (hA_mem k.succ z).mp hz_succ k (Nat.lt_succ_self k)
      have hzH : z ∈ H k := ⟨hz_cast, le_of_eq hz_bk⟩
      let z' : affineSpan ℝ (H k) := ⟨z, subset_affineSpan ℝ (H k) hzH⟩
      refine ⟨z', ?_, rfl⟩; rw [← closure_sdiff_interior]; refine ⟨subset_closure hzH, ?_⟩
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]; rintro ⟨r, hr_pos, hr_sub⟩
      obtain ⟨hw_cast, _⟩ := add_half_smul_mem_slice
        ((hA_mem k.castSucc x).mpr fun _ _ ↦ by simp) hz_cast
        (by rw [AffineSubspace.direction_mk', mem_orthogonal_span_image_iff]
            intro j hj; exact b.orthonormal.inner_eq_zero (ne_of_gt hj))
        (b.orthonormal.norm_eq_one k) hz_bk hr_pos
      have hw'_ball : (⟨z + (r / 2) • b k, (hspan_H k).symm ▸ hw_cast⟩ :
          affineSpan ℝ (H k)) ∈ Metric.ball z' r := by
        rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, add_sub_cancel_left z _,
          norm_smul, b.orthonormal.norm_eq_one, mul_one, Real.norm_of_nonneg (by positivity)]
        exact half_lt_self hr_pos
      have hwH : z + (r / 2) • b k ∈ H k := hr_sub hw'_ball; linarith [hwH.2]
    · intro z hz_front; obtain ⟨z', hz'_front, rfl⟩ := mem_intrinsicFrontier.mp hz_front
      have hz_cast : (z' : E) ∈ (A k.castSucc : Set E) := hspan_H k ▸ z'.2
      have hz_le : ⟪(z' : E) - x, b k⟫_ℝ ≤ 0 := (intrinsicFrontier_subset (hHclosed k) hz_front).2
      have hz_eq : ⟪(z' : E) - x, b k⟫_ℝ = 0 := by
        refine le_antisymm hz_le ?_; by_contra hlt; push Not at hlt
        let U : Set (affineSpan ℝ (H k)) :=
          ((↑) : affineSpan ℝ (H k) → E) ⁻¹' {w : E | ⟪w - x, b k⟫_ℝ < 0}
        have hU_sub : U ⊆ ((↑) ⁻¹' H k : Set (affineSpan ℝ (H k))) :=
          fun w' hw' ↦ ⟨hspan_H k ▸ w'.2, le_of_lt hw'⟩
        have hz'_int : z' ∈ interior ((↑) ⁻¹' H k : Set (affineSpan ℝ (H k))) :=
          interior_maximal hU_sub
            ((isOpen_lt ((continuous_id.sub continuous_const).inner continuous_const)
              continuous_const).preimage continuous_subtype_val) hlt
        rw [← closure_sdiff_interior] at hz'_front; exact hz'_front.2 hz'_int
      rw [hA_mem]; intro j hj
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj_lt | hj_eq
      · exact (hA_mem k.castSucc (z' : E)).mp hz_cast j hj_lt
      · exact (Fin.ext hj_eq : j = k) ▸ hz_eq
  have hxfront : ∀ k : Fin (Module.finrank ℝ E), x ∈ intrinsicFrontier ℝ (H k) := fun k ↦ by
    rw [← hAfront k, hA_mem]; intro j _; simp
  have hF_eq : flagHalfspaceOfBasis x b =
      insert x (⋃ k : Fin (Module.finrank ℝ E), intrinsicInterior ℝ (H k)) := by
    rw [flagHalfspaceOfBasis_def]; congr 1; ext y
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]; refine exists_congr fun k ↦ ?_
    rw [← closure_sdiff_intrinsicFrontier (H k), (hHclosed k).closure_eq, ← hAfront k]
    change (∀ j : Fin (Module.finrank ℝ E), j < k → ⟪y - x, b j⟫_ℝ = 0) ∧ ⟪y - x, b k⟫_ℝ < 0 ↔
      (y ∈ (A k.castSucc : Set E) ∧ ⟪y - x, b k⟫_ℝ ≤ 0) ∧ y ∉ (A k.succ : Set E)
    rw [hA_mem k.castSucc y, hA_mem k.succ y]
    refine ⟨fun ⟨hy_lt, hy_k⟩ ↦ ⟨⟨hy_lt, le_of_lt hy_k⟩, fun hy_succ ↦ by
        have h0 := hy_succ k (Nat.lt_succ_self k); linarith⟩,
      fun ⟨⟨hy_lt, hy_le⟩, hy_not_succ⟩ ↦ ⟨hy_lt, lt_of_le_of_ne hy_le fun heq ↦
        hy_not_succ fun j hj ↦ ?_⟩⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj_lt | hj_eq
    · exact hy_lt j hj_lt
    · exact (Fin.ext hj_eq : j = k) ▸ heq
  exact ⟨A, H, hA0, hAd, hdim, hHsub, hHconv, hHclosed, hHne, hxfront, hAfront, hF_eq⟩

/-- Structural equivalence between the geometric inductive definition `IsFlagHalfspaceAt` and
the orthonormal-basis representation `flagHalfspaceOfBasis`. -/
theorem isFlagHalfspaceAt_iff_exists_orthonormalBasis {x : E} {F : Set E} :
    IsFlagHalfspaceAt x F ↔
      ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E, F = flagHalfspaceOfBasis x b :=
  ⟨exists_orthonormalBasis_of_isFlagHalfspaceAt, fun ⟨b, hb⟩ ↦
    hb ▸ isFlagHalfspaceAt_flagHalfspaceOfBasis x b⟩

end Equivalence

/-! ### 3. Topological, Measurability, Containment, and Shift API -/

section BasicAPI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every flag halfspace centered at `x` contains `x`. -/
theorem mem_self_of_isFlagHalfspaceAt {x : E} {F : Set E} (hF : IsFlagHalfspaceAt x F) :
    x ∈ F := by
  obtain ⟨b, rfl⟩ := isFlagHalfspaceAt_iff_exists_orthonormalBasis.mp hF
  exact self_mem_flagHalfspaceOfBasis x b

/-- Every flag halfspace is nonempty. -/
theorem IsFlagHalfspaceAt.nonempty {x : E} {F : Set E} (hF : IsFlagHalfspaceAt x F) :
    F.Nonempty :=
  ⟨x, mem_self_of_isFlagHalfspaceAt hF⟩

/-- Every flag halfspace is Borel measurable. -/
theorem IsFlagHalfspaceAt.measurableSet [MeasurableSpace E] [BorelSpace E]
    {x : E} {F : Set E} (hF : IsFlagHalfspaceAt x F) : MeasurableSet F := by
  obtain ⟨b, rfl⟩ := isFlagHalfspaceAt_iff_exists_orthonormalBasis.mp hF
  rw [flagHalfspaceOfBasis_def, Set.insert_eq]
  exact (MeasurableSet.singleton x).union
    (MeasurableSet.iUnion fun k ↦ measurableSet_flag_slice x b k)

/-- In a nontrivial space, every flag halfspace centered at `x` is contained in a closed
halfspace through `x`. -/
theorem IsFlagHalfspaceAt.subset_closedHalfspace [Nontrivial E] {x : E} {F : Set E}
    (hF : IsFlagHalfspaceAt x F) :
    ∃ H ∈ closedHalfspacesThrough x, F ⊆ H := by
  obtain ⟨b, rfl⟩ := isFlagHalfspaceAt_iff_exists_orthonormalBasis.mp hF
  let k₀ : Fin (Module.finrank ℝ E) := ⟨0, Module.finrank_pos⟩
  have hk₀_ne : b k₀ ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [b.orthonormal.norm_eq_one]; exact one_ne_zero)
  refine ⟨{y : E | ⟪y - x, b k₀⟫_ℝ ≤ 0}, ⟨b k₀, hk₀_ne, rfl⟩, fun y hy ↦ ?_⟩
  rw [mem_flagHalfspaceOfBasis_iff] at hy; rcases hy with rfl | ⟨k, hk_lt, hk_neg⟩
  · simp
  · rcases eq_or_ne k k₀ with rfl | hne
    · exact le_of_lt hk_neg
    · exact le_of_eq (hk_lt k₀ (Fin.lt_def.mpr (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hne))))

/-- Translating a flag halfspace centered at `x` by `v` produces a flag halfspace centered at
`x + v`. -/
theorem IsFlagHalfspaceAt.vadd {x : E} {F : Set E} (hF : IsFlagHalfspaceAt x F) (v : E) :
    IsFlagHalfspaceAt (x + v) ((fun z ↦ z + v) '' F) := by
  obtain ⟨b, rfl⟩ := isFlagHalfspaceAt_iff_exists_orthonormalBasis.mp hF
  have himg : (fun z ↦ z + v) '' flagHalfspaceOfBasis x b = flagHalfspaceOfBasis (x + v) b := by
    ext y; simp only [Set.mem_image, mem_flagHalfspaceOfBasis_iff]; constructor
    · rintro ⟨z, rfl | ⟨k, hk_lt, hk_neg⟩, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨k, fun j hj ↦ by simpa [add_sub_add_right_eq_sub] using hk_lt j hj,
          by simpa [add_sub_add_right_eq_sub] using hk_neg⟩
    · rintro (rfl | ⟨k, hk_lt, hk_neg⟩)
      · exact ⟨x, Or.inl rfl, rfl⟩
      · refine ⟨y - v, Or.inr ⟨k, fun j hj ↦ ?_, ?_⟩, sub_add_cancel y v⟩
        · rw [(by abel : y - v - x = y - (x + v))]; exact hk_lt j hj
        · rw [(by abel : y - v - x = y - (x + v))]; exact hk_neg
  rw [himg]; exact isFlagHalfspaceAt_flagHalfspaceOfBasis (x + v) b

end BasicAPI

/-! ### 4. Open-Slab and Open-Segment Lemmas -/

section ShiftAndSegment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Shifting a flag halfspace `F` centered at `x` by `y - x` for any `y ∈ F \ {x}` produces a
flag halfspace centered at `y` contained in `F \ {x}`. -/
theorem vadd_flagHalfspace_subset_sdiff {x y : E} {F : Set E}
    (hF : IsFlagHalfspaceAt x F) (hy : y ∈ F \ {x}) :
    IsFlagHalfspaceAt y ((fun z ↦ z + (y - x)) '' F) ∧
      (fun z ↦ z + (y - x)) '' F ⊆ F \ {x} := by
  refine ⟨by simpa [add_sub_cancel] using hF.vadd (y - x), ?_⟩
  obtain ⟨b, rfl⟩ := isFlagHalfspaceAt_iff_exists_orthonormalBasis.mp hF
  rcases hy with ⟨hyF, hyx⟩; rw [mem_flagHalfspaceOfBasis_iff] at hyF
  rcases hyF with hy_eq | ⟨k, hk_lt, hk_neg⟩
  · exact False.elim (hyx hy_eq)
  · rintro _ ⟨z, hzF, rfl⟩; dsimp only
    have hsplit : z + (y - x) - x = (z - x) + (y - x) := by abel
    have hex_slice : ∃ m₀ : Fin (Module.finrank ℝ E),
        (∀ j : Fin (Module.finrank ℝ E), j < m₀ → ⟪z + (y - x) - x, b j⟫_ℝ = 0) ∧
          ⟪z + (y - x) - x, b m₀⟫_ℝ < 0 := by
      rw [mem_flagHalfspaceOfBasis_iff] at hzF; rcases hzF with hz_eq | ⟨m, hm_lt, hm_neg⟩
      · rw [hz_eq, add_sub_cancel]; exact ⟨k, hk_lt, hk_neg⟩
      · rcases lt_trichotomy k m with hkm | rfl | hmk
        · exact ⟨k, fun j hj ↦ by
            rw [hsplit, inner_add_left, hm_lt j (hj.trans hkm), hk_lt j hj, add_zero],
            by rw [hsplit, inner_add_left, hm_lt k hkm, zero_add]; exact hk_neg⟩
        · exact ⟨k, fun j hj ↦ by
            rw [hsplit, inner_add_left, hm_lt j hj, hk_lt j hj, add_zero],
            by rw [hsplit, inner_add_left]; linarith⟩
        · exact ⟨m, fun j hj ↦ by
            rw [hsplit, inner_add_left, hm_lt j hj, hk_lt j (hj.trans hmk), add_zero],
            by rw [hsplit, inner_add_left, hk_lt m hmk, add_zero]; exact hm_neg⟩
    obtain ⟨m₀, hm₀_lt, hm₀_neg⟩ := hex_slice
    refine ⟨mem_flagHalfspaceOfBasis_iff.mpr (Or.inr ⟨m₀, hm₀_lt, hm₀_neg⟩), fun hwx ↦ ?_⟩
    rw [hwx, sub_self, inner_zero_left] at hm₀_neg; linarith

/-- Basis-level relative outer normal and open-slab containment for a flag halfspace restricted
to a nontrivial submodule `V`. -/
theorem exists_relOuterNormal_openSlab_of_basis {x : E}
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    {V : Submodule ℝ E} (hV : ∃ v ∈ V, v ≠ 0) :
    ∃ (J : Fin (Module.finrank ℝ E)) (u₀ : E),
      (∀ j : Fin (Module.finrank ℝ E), j < J → ∀ v ∈ V, ⟪v, b j⟫_ℝ = 0) ∧
      u₀ ∈ V ∧ ‖u₀‖ = 1 ∧ 0 < ⟪u₀, b J⟫_ℝ ∧
      (∀ v ∈ V, ⟪v, b J⟫_ℝ = ⟪v, u₀⟫_ℝ * ⟪u₀, b J⟫_ℝ) ∧
      (∀ a : E, a - x ∈ V → ⟪a - x, u₀⟫_ℝ < 0 →
        a ∈ flagHalfspaceOfBasis x b \ {x} ∧
        {z : E | z - x ∈ V ∧ ⟪a - x, u₀⟫_ℝ < ⟪z - x, u₀⟫_ℝ ∧ ⟪z - x, u₀⟫_ℝ < 0} ⊆
          flagHalfspaceOfBasis x b \
            ((fun z ↦ z + (a - x)) '' flagHalfspaceOfBasis x b)) := by
  classical
  obtain ⟨v₀, hv₀V, hv₀_ne⟩ := hV
  have hex : ∃ k : Fin (Module.finrank ℝ E), ∃ v ∈ V, ⟪v, b k⟫_ℝ ≠ 0 := by
    by_contra hno; push Not at hno
    exact hv₀_ne (eq_zero_of_forall_inner_eq_zero b fun k ↦ hno k v₀ hv₀V)
  let J : Fin (Module.finrank ℝ E) := Fin.find _ hex
  have hJ_spec : ∃ v ∈ V, ⟪v, b J⟫_ℝ ≠ 0 := Fin.find_spec hex
  have hJ_min : ∀ j : Fin (Module.finrank ℝ E), j < J → ∀ v ∈ V, ⟪v, b j⟫_ℝ = 0 :=
    fun j hj v hv ↦ by have hnot := Fin.find_min hex hj; push Not at hnot; exact hnot v hv
  let p : E := V.starProjection (b J)
  have hp_inner : ∀ v ∈ V, ⟪v, b J⟫_ℝ = ⟪v, p⟫_ℝ := fun v hv ↦ by
    have h0 : ⟪b J - p, v⟫_ℝ = 0 := V.starProjection_inner_eq_zero (b J) v hv
    rw [inner_sub_left, sub_eq_zero] at h0
    calc ⟪v, b J⟫_ℝ = ⟪b J, v⟫_ℝ := real_inner_comm _ _
      _ = ⟪p, v⟫_ℝ := h0
      _ = ⟪v, p⟫_ℝ := real_inner_comm _ _
  have hp_ne : p ≠ 0 := by
    obtain ⟨w, hwV, hw_ne⟩ := hJ_spec
    intro hp0; apply hw_ne; rw [hp_inner w hwV, hp0, inner_zero_right]
  let u₀ : E := ‖p‖⁻¹ • p
  have hu₀V : u₀ ∈ V := V.smul_mem _ (V.starProjection_apply_mem (b J))
  have hu₀_pos : 0 < ⟪u₀, b J⟫_ℝ := by
    rw [hp_inner u₀ hu₀V]; simp only [u₀, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp_ne
    have heq : ‖p‖⁻¹ * ‖p‖ ^ 2 = ‖p‖ := by field_simp
    rwa [heq]
  have hu₀_eq : ∀ v ∈ V, ⟪v, b J⟫_ℝ = ⟪v, u₀⟫_ℝ * ⟪u₀, b J⟫_ℝ := fun v hv ↦ by
    rw [hp_inner v hv, hp_inner u₀ hu₀V]
    simp only [u₀, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hp_ne0 : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp_ne; field_simp
  refine ⟨J, u₀, hJ_min, hu₀V, norm_smul_inv_norm hp_ne, hu₀_pos, hu₀_eq, fun a haV ha_neg ↦ ?_⟩
  refine ⟨⟨mem_flagHalfspaceOfBasis_iff.mpr (Or.inr ⟨J, fun j hj ↦ hJ_min j hj (a - x) haV,
      by rw [hu₀_eq (a - x) haV]; exact mul_neg_of_neg_of_pos ha_neg hu₀_pos⟩),
      fun hax ↦ by rw [hax, sub_self, inner_zero_left] at ha_neg; linarith⟩,
    fun z ⟨hzV, haz_lt, hz_neg⟩ ↦ ⟨mem_flagHalfspaceOfBasis_iff.mpr
      (Or.inr ⟨J, fun j hj ↦ hJ_min j hj (z - x) hzV,
        by rw [hu₀_eq (z - x) hzV]; exact mul_neg_of_neg_of_pos hz_neg hu₀_pos⟩), ?_⟩⟩
  rintro ⟨w, hwF, hwz⟩
  have hwx : w - x = (z - x) - (a - x) := by
    rw [← (hwz : w + (a - x) = z)]; simp only [sub_eq_add_neg]; abel
  have hwV : w - x ∈ V := hwx ▸ V.sub_mem hzV haV
  have hw_J : 0 < ⟪w - x, b J⟫_ℝ := by
    rw [hu₀_eq (w - x) hwV, hwx, inner_sub_left]; exact mul_pos (sub_pos.mpr haz_lt) hu₀_pos
  rw [mem_flagHalfspaceOfBasis_iff] at hwF; rcases hwF with rfl | ⟨m, hm_lt, hm_neg⟩
  · rw [sub_self, inner_zero_left] at hw_J; linarith
  · rcases lt_trichotomy m J with hmJ | rfl | hJm
    · have h0 := hJ_min m hmJ (w - x) hwV; linarith
    · linarith
    · have h0 := hm_lt J hJm; linarith

/-- For any flag halfspace `F` centered at `x` and any nontrivial submodule `V`, there exists a
unit vector `u₀ ∈ V` such that for any `a ∈ E` with `a - x ∈ V` and `⟪a - x, u₀⟫_ℝ < 0`,
`a ∈ F \ {x}` and the open slab
`{z : E | z - x ∈ V ∧ ⟪a - x, u₀⟫_ℝ < ⟪z - x, u₀⟫_ℝ ∧ ⟪z - x, u₀⟫_ℝ < 0}` is contained in
`F \ ((fun z ↦ z + (a - x)) '' F)`. -/
theorem exists_openSlab_subset_sdiff_vadd_flagHalfspace {x : E} {F : Set E}
    (hF : IsFlagHalfspaceAt x F) {V : Submodule ℝ E} (hV : ∃ v ∈ V, v ≠ 0) :
    ∃ u₀ ∈ V, ‖u₀‖ = 1 ∧
      ∀ a : E, a - x ∈ V → ⟪a - x, u₀⟫_ℝ < 0 →
        a ∈ F \ {x} ∧
        {z : E | z - x ∈ V ∧ ⟪a - x, u₀⟫_ℝ < ⟪z - x, u₀⟫_ℝ ∧ ⟪z - x, u₀⟫_ℝ < 0} ⊆
          F \ ((fun z ↦ z + (a - x)) '' F) := by
  obtain ⟨b, rfl⟩ := isFlagHalfspaceAt_iff_exists_orthonormalBasis.mp hF
  obtain ⟨_, u₀, _, hu₀V, hu₀_norm, _, _, hslab⟩ := exists_relOuterNormal_openSlab_of_basis b hV
  exact ⟨u₀, hu₀V, hu₀_norm, hslab⟩

/-- If `x` lies in the open line segment between distinct points `y` and `z` and `F` is a flag
halfspace centered at `x`, then `F \ {x}` contains one of `y, z` while the other lies outside
`F`. -/
theorem exists_unique_mem_flagHalfspace_sdiff_of_mem_openSegment {x y z : E} {F : Set E}
    (hF : IsFlagHalfspaceAt x F) (hyz : y ≠ z) (hx : x ∈ openSegment ℝ y z) :
    (y ∈ F \ {x} ∧ z ∉ F) ∨ (z ∈ F \ {x} ∧ y ∉ F) := by
  classical
  obtain ⟨b, rfl⟩ := isFlagHalfspaceAt_iff_exists_orthonormalBasis.mp hF
  obtain ⟨r, s, hr_pos, hs_pos, hrs, rfl⟩ := hx
  set x₀ : E := r • y + s • z
  have hy_sub : y - x₀ = s • (y - z) := by
    calc y - (r • y + s • z) = (r + s) • y - (r • y + s • z) := by rw [hrs, one_smul]
      _ = s • (y - z) := by simp only [add_smul, smul_sub]; abel
  have hz_sub : z - x₀ = (-r) • (y - z) := by
    calc z - (r • y + s • z) = (r + s) • z - (r • y + s • z) := by rw [hrs, one_smul]
      _ = (-r) • (y - z) := by simp only [add_smul, neg_smul, smul_sub]; abel
  have hyx_ne : y - x₀ ≠ 0 := by
    rw [hy_sub]; exact smul_ne_zero (ne_of_gt hs_pos) (sub_ne_zero.mpr hyz)
  have hex : ∃ k : Fin (Module.finrank ℝ E), ⟪y - x₀, b k⟫_ℝ ≠ 0 := by
    by_contra hno; push Not at hno; exact hyx_ne (eq_zero_of_forall_inner_eq_zero b hno)
  let J : Fin (Module.finrank ℝ E) := Fin.find _ hex
  have hJ_ne : ⟪y - x₀, b J⟫_ℝ ≠ 0 := Fin.find_spec hex
  have hJ_min : ∀ j : Fin (Module.finrank ℝ E), j < J → ⟪y - x₀, b j⟫_ℝ = 0 :=
    fun j hj ↦ by simpa using Fin.find_min hex hj
  have hrel : ∀ k : Fin (Module.finrank ℝ E),
      ⟪z - x₀, b k⟫_ℝ = -(r / s) * ⟪y - x₀, b k⟫_ℝ := fun k ↦ by
    rw [hz_sub, hy_sub, real_inner_smul_left, real_inner_smul_left]
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos; field_simp
  have hzJ_min : ∀ j : Fin (Module.finrank ℝ E), j < J → ⟪z - x₀, b j⟫_ℝ = 0 :=
    fun j hj ↦ by rw [hrel j, hJ_min j hj, mul_zero]
  have not_mem_of_pos : ∀ w : E, (∀ j : Fin (Module.finrank ℝ E), j < J → ⟪w - x₀, b j⟫_ℝ = 0) →
      0 < ⟪w - x₀, b J⟫_ℝ → w ∉ flagHalfspaceOfBasis x₀ b := by
    intro w hw_lt hw_pos hwF; rw [mem_flagHalfspaceOfBasis_iff] at hwF
    rcases hwF with rfl | ⟨m, hm_lt, hm_neg⟩
    · rw [sub_self, inner_zero_left] at hw_pos; linarith
    · rcases lt_trichotomy m J with hmJ | rfl | hJm
      · have h0 := hw_lt m hmJ; linarith
      · linarith
      · have h0 := hm_lt J hJm; linarith
  rcases lt_or_gt_of_ne hJ_ne with hyJ_neg | hyJ_pos
  · exact Or.inl ⟨⟨mem_flagHalfspaceOfBasis_iff.mpr (Or.inr ⟨J, hJ_min, hyJ_neg⟩),
      hyx_ne ∘ sub_eq_zero.mpr⟩, not_mem_of_pos z hzJ_min
      (by rw [hrel J, neg_mul_comm]; exact mul_pos (div_pos hr_pos hs_pos) (neg_pos.mpr hyJ_neg))⟩
  · have hzJ_neg : ⟪z - x₀, b J⟫_ℝ < 0 := by
      rw [hrel J, neg_mul]; exact neg_lt_zero.mpr (mul_pos (div_pos hr_pos hs_pos) hyJ_pos)
    exact Or.inr ⟨⟨mem_flagHalfspaceOfBasis_iff.mpr (Or.inr ⟨J, hzJ_min, hzJ_neg⟩),
      (fun h0 : z - x₀ = 0 ↦ by rw [h0, inner_zero_left] at hzJ_neg; linarith) ∘ sub_eq_zero.mpr⟩,
      not_mem_of_pos y hJ_min hyJ_pos⟩

end ShiftAndSegment

/-! ### 5. Pokorný–Laketa–Nagy Minimization Theorem and Planar Witnesses -/

section Minimization

/-- A flag halfspace `F` centered at `x` is a minimizing flag halfspace for `μ` at `x` if
`IsFlagHalfspaceAt x F` and `μ.real F = halfspaceDepth μ x`. -/
@[expose] def IsMinimizingFlagHalfspace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E]
    (μ : Measure E) (x : E) (F : Set E) : Prop :=
  IsFlagHalfspaceAt x F ∧ μ.real F = halfspaceDepth μ x

/-- Definitional characterization of `IsMinimizingFlagHalfspace`. -/
theorem isMinimizingFlagHalfspace_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E]
    (μ : Measure E) (x : E) (F : Set E) :
    IsMinimizingFlagHalfspace μ x F ↔
      IsFlagHalfspaceAt x F ∧ μ.real F = halfspaceDepth μ x :=
  Iff.rfl

/-- Grind characterization of `IsMinimizingFlagHalfspace`. -/
@[grind =]
theorem isMinimizingFlagHalfspace_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E]
    {μ : Measure E} {x : E} {F : Set E} :
    IsMinimizingFlagHalfspace μ x F ↔
      IsFlagHalfspaceAt x F ∧ μ.real F = halfspaceDepth μ x :=
  Iff.rfl

private lemma tendsto_indicator_of_eventually_mem {E : Type*} (S : ℕ → Set E) (T : Set E)
    {y : E} (hyT : y ∈ T) (hev : ∀ᶠ n in atTop, y ∈ S n) :
    Tendsto (fun n ↦ (S n).indicator (1 : E → ℝ) y) atTop
      (𝓝 (T.indicator (1 : E → ℝ) y)) := by
  classical
  rw [Set.indicator_of_mem hyT]
  exact tendsto_const_nhds.congr' (hev.mono fun _ hn ↦ (Set.indicator_of_mem hn _).symm)

private lemma tendsto_indicator_of_eventually_notMem {E : Type*} (S : ℕ → Set E) (T : Set E)
    {y : E} (hyT : y ∉ T) (hev : ∀ᶠ n in atTop, y ∉ S n) :
    Tendsto (fun n ↦ (S n).indicator (1 : E → ℝ) y) atTop
      (𝓝 (T.indicator (1 : E → ℝ) y)) := by
  classical
  rw [Set.indicator_of_notMem hyT]
  exact tendsto_const_nhds.congr' (hev.mono fun _ hn ↦ (Set.indicator_of_notMem hn _).symm)

private lemma tendsto_measureReal_of_tendsto_indicator {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] (S : ℕ → Set E) (T : Set E)
    (hS : ∀ n, MeasurableSet (S n)) (hT : MeasurableSet T)
    (hlim : ∀ y : E, Tendsto (fun n ↦ (S n).indicator (1 : E → ℝ) y) atTop
      (𝓝 (T.indicator (1 : E → ℝ) y))) :
    Tendsto (fun n ↦ μ.real (S n)) atTop (𝓝 (μ.real T)) := by
  classical
  have htend : Tendsto (fun n ↦ ∫ y, (S n).indicator (1 : E → ℝ) y ∂μ) atTop
      (𝓝 (∫ y, T.indicator (1 : E → ℝ) y ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (measurable_const.indicator (hS n)).aestronglyMeasurable)
      (integrable_const (1 : ℝ)) (fun n ↦ ae_of_all μ fun y ↦ ?_) (ae_of_all μ hlim)
    rw [Real.norm_eq_abs, Set.indicator_apply]; split_ifs <;> norm_num
  simpa only [integral_indicator_one (hS _), integral_indicator_one hT] using htend

/-- Halfspace depth at `x` is bounded above by the `Measure.real` mass of every flag halfspace
centered at `x`, proved via polynomial normal perturbation and Dominated Convergence. -/
theorem halfspaceDepth_le_measureReal_of_isFlagHalfspaceAt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] {x : E} {F : Set E}
    (hF : IsFlagHalfspaceAt x F) :
    halfspaceDepth μ x ≤ μ.real F := by
  classical
  obtain ⟨b, rfl⟩ := isFlagHalfspaceAt_iff_exists_orthonormalBasis.mp hF
  have hF_meas := (isFlagHalfspaceAt_flagHalfspaceOfBasis x b).measurableSet
  let d : ℕ := Module.finrank ℝ E; let k₀ : Fin d := ⟨0, Module.finrank_pos⟩
  let v : ℝ → E := fun t ↦ ∑ j : Fin d, t ^ j.val • b j
  have hv_ne : ∀ t : ℝ, v t ≠ 0 := fun t ht ↦ by
    have h1 : ⟪v t, b k₀⟫_ℝ = 1 := by
      simp only [v, sum_inner, real_inner_smul_left]; rw [Finset.sum_eq_single k₀]
      · simp [k₀, b.orthonormal.norm_eq_one]
      · intro j _ hj; rw [b.orthonormal.inner_eq_zero hj, mul_zero]
      · intro hk₀; exact False.elim (hk₀ (Finset.mem_univ k₀))
    rw [ht, inner_zero_left] at h1; exact zero_ne_one h1
  let tseq : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 1)
  have htseq_pos : ∀ n : ℕ, 0 < tseq n := fun n ↦ by positivity
  have htseq_tend : Tendsto tseq atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))
      atTop (𝓝 0))
  let H : ℕ → Set E := fun n ↦ {y : E | ⟪y - x, v (tseq n)⟫_ℝ ≤ 0}
  have hH_mem : ∀ n : ℕ, H n ∈ closedHalfspacesThrough x :=
    fun n ↦ ⟨v (tseq n), hv_ne (tseq n), rfl⟩
  have hlim_ind : ∀ y : E,
      Tendsto (fun n : ℕ ↦ (H n).indicator (1 : E → ℝ) y) atTop
        (𝓝 ((flagHalfspaceOfBasis x b).indicator (1 : E → ℝ) y)) := by
    intro y; by_cases hyx : y = x
    · subst hyx
      exact tendsto_indicator_of_eventually_mem H (flagHalfspaceOfBasis y b)
        (self_mem_flagHalfspaceOfBasis y b) (Eventually.of_forall fun n ↦ by simp [H])
    · have hex : ∃ j : Fin d, ⟪y - x, b j⟫_ℝ ≠ 0 := by
        by_contra hno; push Not at hno
        exact hyx (sub_eq_zero.mp (eq_zero_of_forall_inner_eq_zero b hno))
      let k : Fin d := Fin.find _ hex
      have hk_ne : ⟪y - x, b k⟫_ℝ ≠ 0 := Fin.find_spec hex
      have hk_min : ∀ j : Fin d, j < k → ⟪y - x, b j⟫_ℝ = 0 :=
        fun j hj ↦ by simpa using Fin.find_min hex hj
      let g : ℝ → ℝ := fun t ↦ ⟪y - x, b k⟫_ℝ +
        ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ k < j), t ^ (j.val - k.val) * ⟪y - x, b j⟫_ℝ
      have hg_zero : g 0 = ⟪y - x, b k⟫_ℝ := by
        simp only [g]
        rw [Finset.sum_eq_zero fun j hj ↦ by
          rw [Finset.mem_filter] at hj
          rw [zero_pow (Nat.sub_ne_zero_of_lt hj.2), zero_mul], add_zero]
      have hg_tend : Tendsto (fun n : ℕ ↦ g (tseq n)) atTop (𝓝 ⟪y - x, b k⟫_ℝ) := by
        rw [← hg_zero]; exact (by fun_prop : Continuous g).continuousAt.tendsto.comp htseq_tend
      have hinner_eq : ∀ t : ℝ, ⟪y - x, v t⟫_ℝ = t ^ k.val * g t := by
        intro t; simp only [v, g, inner_sum, real_inner_smul_right]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d ↦ k < j)]
        have hle_sum : (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ ¬ k < j),
            t ^ j.val * ⟪y - x, b j⟫_ℝ) = t ^ k.val * ⟪y - x, b k⟫_ℝ := by
          rw [Finset.sum_eq_single k]
          · intro j hj hjk; rw [Finset.mem_filter, not_lt] at hj
            rw [hk_min j (lt_of_le_of_ne hj.2 hjk), mul_zero]
          · intro hk_not
            exact False.elim (hk_not (Finset.mem_filter.mpr ⟨Finset.mem_univ k, lt_irrefl k⟩))
        rw [hle_sum, add_comm, mul_add, Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_filter] at hj
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt hj.2)]
      rcases lt_or_gt_of_ne hk_ne with hk_neg | hk_pos
      · refine tendsto_indicator_of_eventually_mem H (flagHalfspaceOfBasis x b)
          (mem_flagHalfspaceOfBasis_iff.mpr (Or.inr ⟨k, hk_min, hk_neg⟩)) ?_
        filter_upwards [(tendsto_order.1 hg_tend).2 0 hk_neg] with n hn
        simp only [H, Set.mem_ofPred_eq, hinner_eq]
        exact le_of_lt (mul_neg_of_pos_of_neg (pow_pos (htseq_pos n) k.val) hn)
      · have hyF : y ∉ flagHalfspaceOfBasis x b := by
          rw [mem_flagHalfspaceOfBasis_iff]; rintro (rfl | ⟨m, hm_lt, hm_neg⟩)
          · exact hyx rfl
          · rcases lt_trichotomy m k with hmk | rfl | hkm
            · have h0 := hk_min m hmk; linarith
            · linarith
            · have h0 := hm_lt k hkm; linarith
        refine tendsto_indicator_of_eventually_notMem H (flagHalfspaceOfBasis x b) hyF ?_
        filter_upwards [(tendsto_order.1 hg_tend).1 0 hk_pos] with n hn
        simp only [H, Set.mem_ofPred_eq, hinner_eq, not_le]
        exact mul_pos (pow_pos (htseq_pos n) k.val) hn
  exact ge_of_tendsto (tendsto_measureReal_of_tendsto_indicator μ H (flagHalfspaceOfBasis x b)
    (fun n ↦ measurableSet_of_mem_closedHalfspacesThrough (hH_mem n)) hF_meas hlim_ind)
    (Eventually.of_forall fun n ↦ halfspaceDepth_le_of_mem (hH_mem n))

private noncomputable def projSpan {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} (v : Fin m → E) (j : ℕ) : E →L[ℝ] E :=
  (Submodule.span ℝ (v '' {i : Fin m | i.val < j}))ᗮ.starProjection

private lemma projSpan_snoc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} (v : Fin m → E) (v_new : E) {j : ℕ} (hj : j ≤ m) :
    projSpan (Fin.snoc v v_new) j = projSpan v j := by
  have himg : Fin.snoc v v_new '' {i : Fin (m + 1) | i.val < j} =
      v '' {i : Fin m | i.val < j} := by
    ext z; simp only [Set.mem_image, Set.mem_ofPred_eq]; constructor
    · rintro ⟨i, hi, rfl⟩; have him : i.val < m := lt_of_lt_of_le hi hj
      refine ⟨⟨i.val, him⟩, hi, ?_⟩
      conv_rhs => rw [← (Fin.ext rfl : (⟨i.val, him⟩ : Fin m).castSucc = i), Fin.snoc_castSucc]
    · rintro ⟨i, hi, hzi⟩; exact ⟨i.castSucc, hi, by rw [Fin.snoc_castSucc, hzi]⟩
  simp only [projSpan, himg]

private lemma projSpan_extend {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {r d : ℕ} (_hr : r ≤ d) (v : Fin r → E)
    (b : OrthonormalBasis (Fin d) ℝ E)
    (hb : ∀ i : Fin d, (hi : i.val < r) → b i = v ⟨i.val, hi⟩)
    {j : ℕ} (hj : j ≤ r) : projSpan b j = projSpan v j := by
  have himg : b '' {i : Fin d | i.val < j} = v '' {i : Fin r | i.val < j} := by
    ext z; simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun ⟨i, hi, hzi⟩ ↦ ⟨⟨i.val, lt_of_lt_of_le hi hj⟩, hi,
        hzi ▸ (hb i (lt_of_lt_of_le hi hj)).symm⟩,
      fun ⟨i, hi, hzi⟩ ↦ ⟨⟨i.val, lt_of_lt_of_le i.isLt _hr⟩, hi,
        hzi ▸ hb ⟨i.val, lt_of_lt_of_le i.isLt _hr⟩ i.isLt⟩⟩
  simp only [projSpan, himg]

private lemma exists_orthonormal_subseq_projection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (u : ℕ → E) :
    ∃ (r : ℕ) (_hr : r ≤ Module.finrank ℝ E) (v : Fin r → E) (ψ : ℕ → ℕ),
      StrictMono ψ ∧ Orthonormal ℝ v ∧
      (∀ j : Fin r, (∀ n, projSpan v j.val (u (ψ n)) ≠ 0) ∧
        Tendsto (fun n ↦ (‖projSpan v j.val (u (ψ n))‖)⁻¹ • projSpan v j.val (u (ψ n)))
          atTop (𝓝 (v j))) ∧
      (∀ n, projSpan v r (u (ψ n)) = 0) := by
  classical
  let d : ℕ := Module.finrank ℝ E
  have hind : ∀ k : ℕ, k ≤ d →
      (∃ (r : ℕ) (_hr : r ≤ k) (v : Fin r → E) (ψ : ℕ → ℕ),
        StrictMono ψ ∧ Orthonormal ℝ v ∧
        (∀ j : Fin r, (∀ n, projSpan v j.val (u (ψ n)) ≠ 0) ∧
          Tendsto (fun n ↦ (‖projSpan v j.val (u (ψ n))‖)⁻¹ • projSpan v j.val (u (ψ n)))
            atTop (𝓝 (v j))) ∧
        (∀ n, projSpan v r (u (ψ n)) = 0))
      ∨
      (∃ (v : Fin k → E) (ψ : ℕ → ℕ),
        StrictMono ψ ∧ Orthonormal ℝ v ∧
        (∀ j : Fin k, (∀ n, projSpan v j.val (u (ψ n)) ≠ 0) ∧
          Tendsto (fun n ↦ (‖projSpan v j.val (u (ψ n))‖)⁻¹ • projSpan v j.val (u (ψ n)))
            atTop (𝓝 (v j)))) := by
    intro k; induction k with
    | zero =>
      intro _; right
      exact ⟨Fin.elim0, id, strictMono_id, orthonormal_iff_ite.mpr fun i ↦ Fin.elim0 i,
        fun j ↦ Fin.elim0 j⟩
    | succ k ih =>
      intro hk; rcases ih (Nat.le_of_succ_le hk) with
        ⟨r, hr, v, ψ, hψ, hv, hlim, hzero⟩ | ⟨v, ψ, hψ, hv, hlim⟩
      · exact Or.inl ⟨r, Nat.le_succ_of_le hr, v, ψ, hψ, hv, hlim, hzero⟩
      · by_cases hfreq : ∃ᶠ n in atTop, projSpan v k (u (ψ n)) = 0
        · obtain ⟨η, hη_mono, hη_eq⟩ := extraction_of_frequently_atTop hfreq
          exact Or.inl ⟨k, Nat.le_succ k, v, ψ ∘ η, hψ.comp hη_mono, hv,
            fun j ↦ ⟨fun n ↦ (hlim j).1 (η n), (hlim j).2.comp hη_mono.tendsto_atTop⟩, hη_eq⟩
        · rw [Filter.not_frequently] at hfreq
          obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hfreq
          let ψ₁ : ℕ → ℕ := fun n ↦ ψ (n + N)
          have hψ₁ : StrictMono ψ₁ := fun a b hab ↦ hψ (by omega)
          have hne₁ : ∀ n, projSpan v k (u (ψ₁ n)) ≠ 0 := fun n ↦ hN (n + N) (Nat.le_add_left N n)
          let W : Submodule ℝ E := (Submodule.span ℝ (v '' {i : Fin k | i.val < k}))ᗮ
          let w : ℕ → E := fun n ↦ (‖projSpan v k (u (ψ₁ n))‖)⁻¹ • projSpan v k (u (ψ₁ n))
          have hw_mem : ∀ n, w n ∈ Metric.sphere (0 : E) 1 ∩ (W : Set E) := fun n ↦
            ⟨mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (hne₁ n)),
              W.smul_mem _ (W.starProjection_apply_mem (u (ψ₁ n)))⟩
          have hK := (isCompact_sphere (0 : E) 1).inter_right W.isClosed_of_finiteDimensional
          obtain ⟨v_new, hv_new_mem, η, hη_mono, hη_tend⟩ := hK.tendsto_subseq hw_mem
          let v' : Fin (k + 1) → E := Fin.snoc v v_new
          have hv' : Orthonormal ℝ v' := by
            rw [orthonormal_iff_ite]; refine Fin.lastCases ?_ ?_
            · refine Fin.lastCases
                (by simp [v', mem_sphere_zero_iff_norm.mp hv_new_mem.1]) fun j ↦ ?_
              rw [ite_eq_right (Fin.ne_of_gt (Fin.castSucc_lt_last j))]
              simp only [v', Fin.snoc_last, Fin.snoc_castSucc]; rw [real_inner_comm]
              exact hv_new_mem.2 (v j) (Submodule.subset_span ⟨j, j.isLt, rfl⟩)
            · intro i; refine Fin.lastCases ?_ fun j ↦ ?_
              · rw [ite_eq_right (Fin.ne_of_lt (Fin.castSucc_lt_last i))]
                simp only [v', Fin.snoc_last, Fin.snoc_castSucc]
                exact hv_new_mem.2 (v i) (Submodule.subset_span ⟨i, i.isLt, rfl⟩)
              · simp only [v', Fin.snoc_castSucc, Fin.castSucc_inj]
                exact orthonormal_iff_ite.mp hv i j
          refine Or.inr ⟨v', ψ₁ ∘ η, hψ₁.comp hη_mono, hv', ?_⟩
          refine Fin.lastCases ?_ fun i ↦ ?_
          · have hproj : projSpan v' (Fin.last k).val = projSpan v k := by
              simpa [v'] using projSpan_snoc v v_new le_rfl
            rw [hproj, (by simp [v'] : v' (Fin.last k) = v_new)]
            exact ⟨fun n ↦ hne₁ (η n), hη_tend⟩
          · have hproj : projSpan v' i.castSucc.val = projSpan v i.val := by
              simpa [v'] using projSpan_snoc v v_new (le_of_lt i.isLt)
            rw [hproj, (by simp [v'] : v' i.castSucc = v i)]
            have hsub_mono : StrictMono (fun m : ℕ ↦ η m + N) :=
              fun _ _ hab ↦ Nat.add_lt_add_right (hη_mono hab) N
            exact ⟨fun n ↦ (hlim i).1 (η n + N), (hlim i).2.comp hsub_mono.tendsto_atTop⟩
  rcases hind d le_rfl with ⟨r, hr, v, ψ, hψ, hv, hlim, hzero⟩ | ⟨v, ψ, hψ, hv, hlim⟩
  · exact ⟨r, hr, v, ψ, hψ, hv, hlim, hzero⟩
  · have hsp : Submodule.span ℝ (Set.range v) = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        (by rw [finrank_span_eq_card hv.linearIndependent, Fintype.card_fin])
    have himg : v '' {i : Fin d | i.val < d} = Set.range v := by ext z; simp
    refine ⟨d, le_rfl, v, ψ, hψ, hv, hlim, fun n ↦ ?_⟩
    have hmem_orth : u (ψ n) ∈ (Submodule.span ℝ (v '' {i : Fin d | i.val < d}))ᗮᗮ := by
      rw [himg]; exact Submodule.le_orthogonal_orthogonal _ (hsp.symm ▸ Submodule.mem_top)
    exact (Submodule.ker_starProjection _).ge hmem_orth

/-- **Pokorný–Laketa–Nagy (2022) Minimization Theorem**: in a nontrivial finite-dimensional real
inner product space equipped with a finite Borel measure `μ`, every point `x` admits a minimizing
flag halfspace `F` attaining `μ.real F = halfspaceDepth μ x`. -/
theorem exists_isMinimizingFlagHalfspace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] (x : E) :
    ∃ F : Set E, IsMinimizingFlagHalfspace μ x F := by
  classical
  have hex_H : ∀ n : ℕ, ∃ Hn ∈ closedHalfspacesThrough x,
      μ.real Hn < halfspaceDepth μ x + 1 / ((n : ℝ) + 1) :=
    fun n ↦ exists_mem_closedHalfspacesThrough_lt
      (lt_add_of_pos_right (halfspaceDepth μ x) (by positivity))
  choose H hH_mem hH_lt using hex_H
  have htend_rhs : Tendsto (fun n : ℕ ↦ halfspaceDepth μ x + (1 : ℝ) / ((n : ℝ) + 1)) atTop
      (𝓝 (halfspaceDepth μ x)) := by
    simpa only [add_zero] using tendsto_const_nhds.add
      (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))
        atTop (𝓝 0))
  have htend_H : Tendsto (fun n : ℕ ↦ μ.real (H n)) atTop (𝓝 (halfspaceDepth μ x)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_rhs
      (fun n ↦ halfspaceDepth_le_of_mem (hH_mem n)) (fun n ↦ le_of_lt (hH_lt n))
  have hex_u : ∀ n : ℕ, ∃ u : E, ‖u‖ = 1 ∧ H n = {y : E | ⟪y - x, u⟫_ℝ ≤ 0} := by
    intro n; obtain ⟨w, hw_ne, hw_eq⟩ := (mem_closedHalfspacesThrough_iff).mp (hH_mem n)
    refine ⟨‖w‖⁻¹ • w, norm_smul_inv_norm hw_ne, hw_eq ▸ ?_⟩; ext y
    have hpos : 0 < ‖w‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hw_ne)
    simp only [Set.mem_ofPred_eq, real_inner_smul_right]
    exact ⟨fun h ↦ mul_nonpos_of_nonneg_of_nonpos hpos.le h,
      fun h ↦ nonpos_of_mul_nonpos_right h hpos⟩
  choose u _ hu_eq using hex_u
  obtain ⟨r, hr, v, ψ, hψ, hv, hlim, hzero⟩ := exists_orthonormal_subseq_projection u
  let d : ℕ := Module.finrank ℝ E
  let v_ext : Fin d → E := fun i ↦ if h : i.val < r then v ⟨i.val, h⟩ else 0
  have hv_ext_on : Orthonormal ℝ (({i : Fin d | i.val < r} : Set (Fin d)).domRestrict v_ext) := by
    rw [orthonormal_iff_ite]; intro i₁ i₂
    have hi₁ : i₁.1.val < r := i₁.2; have hi₂ : i₂.1.val < r := i₂.2
    simp only [Set.domRestrict_apply, v_ext]; rw [dite_eq_left hi₁, dite_eq_left hi₂]
    have heq_iff : (⟨i₁.1.val, hi₁⟩ : Fin r) = ⟨i₂.1.val, hi₂⟩ ↔ i₁ = i₂ := by
      simp [Subtype.ext_iff, Fin.ext_iff]
    simpa only [heq_iff] using orthonormal_iff_ite.mp hv ⟨i₁.1.val, hi₁⟩ ⟨i₂.1.val, hi₂⟩
  obtain ⟨b, hb_ext⟩ :=
    hv_ext_on.exists_orthonormalBasis_extension_of_card_eq (Fintype.card_fin d).symm
  have hb_eq : ∀ i : Fin d, (hi : i.val < r) → b i = v ⟨i.val, hi⟩ := fun i hi ↦ by
    have h1 := hb_ext i hi; simp only [v_ext] at h1; rwa [dite_eq_left hi] at h1
  let F : Set E := flagHalfspaceOfBasis x b
  have hF_is : IsFlagHalfspaceAt x F := isFlagHalfspaceAt_flagHalfspaceOfBasis x b
  let G : Set E :=
    {y : E | ∀ j : Fin d, j.val < r → ⟪y - x, b j⟫_ℝ = 0} ∪
      ⋃ j : Fin d, {y : E | j.val < r ∧
        (∀ i : Fin d, i < j → ⟪y - x, b i⟫_ℝ = 0) ∧ ⟪y - x, b j⟫_ℝ < 0}
  have hFG : F ⊆ G := by
    intro y hyF; rw [mem_flagHalfspaceOfBasis_iff] at hyF; rcases hyF with rfl | ⟨k, hk_lt, hk_neg⟩
    · exact Or.inl fun j _ ↦ by simp
    · by_cases hk : k.val < r
      · exact Or.inr (Set.mem_iUnion.mpr ⟨k, hk, hk_lt, hk_neg⟩)
      · exact Or.inl fun j hj ↦ hk_lt j (Fin.lt_def.mpr (lt_of_lt_of_le hj (not_lt.mp hk)))
  have hG_meas : MeasurableSet G := by
    have hleft : MeasurableSet {y : E | ∀ j : Fin d, j.val < r → ⟪y - x, b j⟫_ℝ = 0} := by
      rw [show {y : E | ∀ j : Fin d, j.val < r → ⟪y - x, b j⟫_ℝ = 0} =
          ⋂ j : {j : Fin d // j.val < r}, {y : E | ⟪y - x, b j.1⟫_ℝ = 0} by ext y; simp]
      exact MeasurableSet.iInter fun j ↦
        (isClosed_eq ((continuous_id.sub continuous_const).inner continuous_const)
          continuous_const).measurableSet
    refine hleft.union (MeasurableSet.iUnion fun j ↦ ?_)
    by_cases hj : j.val < r
    · rw [show {y : E | j.val < r ∧ (∀ i : Fin d, i < j → ⟪y - x, b i⟫_ℝ = 0) ∧
          ⟪y - x, b j⟫_ℝ < 0} =
          {y : E | (∀ i : Fin d, i < j → ⟪y - x, b i⟫_ℝ = 0) ∧ ⟪y - x, b j⟫_ℝ < 0}
          by ext y; simp [hj]]
      exact measurableSet_flag_slice x b j
    · rw [show {y : E | j.val < r ∧ (∀ i : Fin d, i < j → ⟪y - x, b i⟫_ℝ = 0) ∧
          ⟪y - x, b j⟫_ℝ < 0} = ∅ by ext y; simp [hj]]
      exact MeasurableSet.empty
  have hlim_ind : ∀ y : E,
      Tendsto (fun n : ℕ ↦ (H (ψ n)).indicator (1 : E → ℝ) y) atTop
        (𝓝 (G.indicator (1 : E → ℝ) y)) := by
    intro y; by_cases hy0 : ∀ j : Fin d, j.val < r → ⟪y - x, b j⟫_ℝ = 0
    · refine tendsto_indicator_of_eventually_mem (fun n ↦ H (ψ n)) G (Or.inl hy0)
        (Eventually.of_forall fun n ↦ ?_)
      rw [hu_eq (ψ n)]; simp only [Set.mem_ofPred_eq]
      let Wr : Submodule ℝ E := (Submodule.span ℝ (b '' {j : Fin d | j.val < r}))ᗮ
      have hproj : Wr.starProjection (u (ψ n)) = 0 := by
        change projSpan b r (u (ψ n)) = 0
        rw [projSpan_extend hr v b hb_eq le_rfl]; exact hzero n
      have hu_ortho : u (ψ n) ∈ Wrᗮ := by
        have hsub := Wr.sub_starProjection_mem_orthogonal (u (ψ n))
        rwa [hproj, sub_zero] at hsub
      exact le_of_eq (hu_ortho (y - x) ((mem_orthogonal_span_image_iff b _ (y - x)).mpr hy0))
    · push Not at hy0; let j_star : Fin d := Fin.find _ hy0
      have hj_spec : j_star.val < r ∧ ⟪y - x, b j_star⟫_ℝ ≠ 0 := Fin.find_spec hy0
      have hj_lt : j_star.val < r := hj_spec.1; have hj_ne : ⟪y - x, b j_star⟫_ℝ ≠ 0 := hj_spec.2
      have hj_min : ∀ i : Fin d, i < j_star → ⟪y - x, b i⟫_ℝ = 0 := fun i hij ↦ by
        have hnot := Fin.find_min hy0 hij; push Not at hnot; exact hnot (lt_trans hij hj_lt)
      have hyG_iff : y ∈ G ↔ ⟪y - x, b j_star⟫_ℝ < 0 := by
        refine ⟨?_, fun hj_neg ↦ Or.inr (Set.mem_iUnion.mpr ⟨j_star, hj_lt, hj_min, hj_neg⟩)⟩
        rintro (hy_all | hy_union)
        · exact False.elim (hj_ne (hy_all j_star hj_lt))
        · obtain ⟨j', hj'_r, hj'_lt, hj'_neg⟩ := Set.mem_iUnion.mp hy_union
          have hle : j_star ≤ j' := by
            by_contra hlt; push Not at hlt; exact Fin.find_min hy0 hlt ⟨hj'_r, ne_of_lt hj'_neg⟩
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact hj'_neg
          · exact False.elim (hj_ne (hj'_lt j_star hlt))
      let Wj : Submodule ℝ E := (Submodule.span ℝ (b '' {i : Fin d | i.val < j_star.val}))ᗮ
      have hy_Wj : y - x ∈ Wj :=
        (mem_orthogonal_span_image_iff b _ (y - x)).mpr (fun i hi ↦ hj_min i hi)
      let jr : Fin r := ⟨j_star.val, hj_lt⟩
      have hinner_proj : ∀ n : ℕ, ⟪y - x, u (ψ n)⟫_ℝ = ‖projSpan v jr.val (u (ψ n))‖ *
          ⟪y - x, (‖projSpan v jr.val (u (ψ n))‖)⁻¹ • projSpan v jr.val (u (ψ n))⟫_ℝ := by
        intro n; have hortho := Wj.sub_starProjection_mem_orthogonal (u (ψ n)) (y - x) hy_Wj
        rw [inner_sub_right, sub_eq_zero] at hortho
        have hproj : Wj.starProjection (u (ψ n)) = projSpan v jr.val (u (ψ n)) := by
          change projSpan b j_star.val (u (ψ n)) = projSpan v jr.val (u (ψ n))
          rw [projSpan_extend hr v b hb_eq (le_of_lt hj_lt)]
        rw [hortho, hproj, real_inner_smul_right]
        have hne : ‖projSpan v jr.val (u (ψ n))‖ ≠ 0 := norm_ne_zero_iff.mpr ((hlim jr).1 n)
        field_simp
      have hcont : Continuous (fun z : E ↦ ⟪y - x, z⟫_ℝ) :=
        Continuous.inner continuous_const continuous_id
      have htend_unit : Tendsto
          (fun n : ℕ ↦ ⟪y - x, (‖projSpan v jr.val (u (ψ n))‖)⁻¹ • projSpan v jr.val (u (ψ n))⟫_ℝ)
          atTop (𝓝 ⟪y - x, b j_star⟫_ℝ) := by
        have hlim' := (hcont.tendsto (v jr)).comp (hlim jr).2
        rwa [(hb_eq j_star hj_lt).symm] at hlim'
      rcases lt_or_gt_of_ne hj_ne with hj_neg | hj_pos
      · refine tendsto_indicator_of_eventually_mem (fun n ↦ H (ψ n)) G (hyG_iff.mpr hj_neg) ?_
        filter_upwards [(tendsto_order.1 htend_unit).2 0 hj_neg] with n hn
        rw [hu_eq (ψ n)]; simp only [Set.mem_ofPred_eq, hinner_proj n]
        exact le_of_lt (mul_neg_of_pos_of_neg (norm_pos_iff.mpr ((hlim jr).1 n)) hn)
      · have hyG : y ∉ G := fun h ↦ absurd (hyG_iff.mp h) (not_lt.mpr (le_of_lt hj_pos))
        refine tendsto_indicator_of_eventually_notMem (fun n ↦ H (ψ n)) G hyG ?_
        filter_upwards [(tendsto_order.1 htend_unit).1 0 hj_pos] with n hn
        rw [hu_eq (ψ n)]; simp only [Set.mem_ofPred_eq, hinner_proj n, not_le]
        exact mul_pos (norm_pos_iff.mpr ((hlim jr).1 n)) hn
  have hG_eq : μ.real G = halfspaceDepth μ x :=
    tendsto_nhds_unique (tendsto_measureReal_of_tendsto_indicator μ (fun n ↦ H (ψ n)) G
      (fun n ↦ measurableSet_of_mem_closedHalfspacesThrough (hH_mem (ψ n))) hG_meas hlim_ind)
      (htend_H.comp hψ.tendsto_atTop)
  exact ⟨F, hF_is, le_antisymm (hG_eq ▸ measureReal_mono hFG (measure_ne_top μ G))
    (halfspaceDepth_le_measureReal_of_isFlagHalfspaceAt μ hF_is)⟩

/-- Infimum characterization of `halfspaceDepth` over flag halfspaces centered at `x`. -/
theorem halfspaceDepth_eq_sInf_flagHalfspace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] (x : E) :
    halfspaceDepth μ x = sInf (Measure.real μ '' {F : Set E | IsFlagHalfspaceAt x F}) := by
  obtain ⟨F₀, hF₀, hF₀_eq⟩ := exists_isMinimizingFlagHalfspace μ x
  apply le_antisymm
  · refine le_csInf ⟨μ.real F₀, Set.mem_image_of_mem (Measure.real μ) hF₀⟩ ?_
    rintro _ ⟨F, hF, rfl⟩; exact halfspaceDepth_le_measureReal_of_isFlagHalfspaceAt μ hF
  · rw [← hF₀_eq]
    refine csInf_le ⟨0, fun _ hr ↦ by rcases hr with ⟨_, _, rfl⟩; exact measureReal_nonneg⟩
      (Set.mem_image_of_mem (Measure.real μ) hF₀)

end Minimization

/-! ### 6. Concrete `EuclideanSpace ℝ (Fin 2)` Witnesses -/

section PlanarWitnesses

private noncomputable def planarFlagBasis :
    OrthonormalBasis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
      (EuclideanSpace ℝ (Fin 2)) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).reindex (finCongr finrank_euclideanSpace_fin.symm)

private lemma planarFlagBasis_eq (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))))
    (j : Fin 2) (hij : i.val = j.val) :
    planarFlagBasis i = EuclideanSpace.single j (1 : ℝ) := by
  simp only [planarFlagBasis, OrthonormalBasis.reindex_apply, EuclideanSpace.basisFun_apply]
  congr 1; exact Fin.ext hij

private lemma planar_flag_eq_of_sign (x : EuclideanSpace ℝ (Fin 2))
    (b : OrthonormalBasis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
      (EuclideanSpace ℝ (Fin 2)))
    (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hb0 : ∀ z : EuclideanSpace ℝ (Fin 2),
      ⟪z, b ⟨0, by rw [finrank_euclideanSpace_fin]; omega⟩⟫_ℝ = s * z 0)
    (hb1 : ∀ z : EuclideanSpace ℝ (Fin 2),
      ⟪z, b ⟨1, by rw [finrank_euclideanSpace_fin]; omega⟩⟫_ℝ = s * z 1) :
    {y : EuclideanSpace ℝ (Fin 2) | s * (y 0 - x 0) < 0 ∨
      (y 0 = x 0 ∧ s * (y 1 - x 1) ≤ 0)} = flagHalfspaceOfBasis x b := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  let i₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) := ⟨0, by omega⟩
  let i₁ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) := ⟨1, by omega⟩
  ext y; rw [mem_flagHalfspaceOfBasis_iff, Set.mem_ofPred_eq]; constructor
  · rintro (hy0 | ⟨hy0, hy1⟩)
    · exact Or.inr ⟨i₀, fun j hj ↦ absurd hj (Nat.not_lt_zero j.val),
        by simpa [i₀, hb0] using hy0⟩
    · rcases eq_or_lt_of_le hy1 with hy1_eq | hy1_lt
      · have hy1_eq' : y 1 = x 1 := by rcases hs with rfl | rfl <;> linarith
        left; ext i; fin_cases i <;> [exact hy0; exact hy1_eq']
      · refine Or.inr ⟨i₁, fun j hj ↦ ?_, by simpa [i₁, hb1] using hy1_lt⟩
        have hj0 : j = i₀ := Fin.ext (Nat.lt_one_iff.mp hj)
        rw [hj0]; simp [i₀, hb0, hy0]
  · rintro (rfl | ⟨k, hk_lt, hk_neg⟩)
    · right; simp
    · have hk_lt2 : k.val < 2 := by omega
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk_lt2 with hk0 | hk1
      · have hk_eq : k = i₀ := Fin.ext (Nat.lt_one_iff.mp hk0)
        rw [hk_eq] at hk_neg; exact Or.inl (by simpa [i₀, hb0] using hk_neg)
      · have hk_eq : k = i₁ := Fin.ext hk1
        have h0_lt : i₀ < k := by rw [Fin.lt_def, hk1]; exact Nat.one_pos
        have h0 := hk_lt i₀ h0_lt
        have hy0 : y 0 = x 0 := by
          have hmul : s * (y 0 - x 0) = 0 := by simpa [i₀, hb0] using h0
          rcases hs with rfl | rfl <;> linarith
        rw [hk_eq] at hk_neg
        exact Or.inr ⟨hy0, le_of_lt (by simpa [i₁, hb1] using hk_neg)⟩

/-- Concrete planar flag halfspace witness at `0` in `EuclideanSpace ℝ (Fin 2)`:
`{y | y 0 < 0 ∨ (y 0 = 0 ∧ y 1 ≤ 0)}`. -/
private theorem isFlagHalfspaceAt_planar_witness :
    IsFlagHalfspaceAt (0 : EuclideanSpace ℝ (Fin 2))
      {y : EuclideanSpace ℝ (Fin 2) | y 0 < 0 ∨ (y 0 = 0 ∧ y 1 ≤ 0)} := by
  have heq := planar_flag_eq_of_sign 0 planarFlagBasis 1 (Or.inl rfl)
    (fun z ↦ by rw [planarFlagBasis_eq ⟨0, _⟩ 0 rfl, EuclideanSpace.inner_single_right]; simp)
    (fun z ↦ by rw [planarFlagBasis_eq ⟨1, _⟩ 1 rfl, EuclideanSpace.inner_single_right]; simp)
  have hset : {y : EuclideanSpace ℝ (Fin 2) | y 0 < 0 ∨ (y 0 = 0 ∧ y 1 ≤ 0)} =
      {y : EuclideanSpace ℝ (Fin 2) | 1 * (y 0 - (0 : EuclideanSpace ℝ (Fin 2)) 0) < 0 ∨
        (y 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 ∧
          1 * (y 1 - (0 : EuclideanSpace ℝ (Fin 2)) 1) ≤ 0)} := by ext y; simp
  rw [hset, heq]; exact isFlagHalfspaceAt_flagHalfspaceOfBasis 0 planarFlagBasis

/-- Concrete minimizing flag halfspace witness for `Measure.dirac 0` at `0` in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isMinimizingFlagHalfspace_dirac_zero :
    IsMinimizingFlagHalfspace (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))) 0
      {y : EuclideanSpace ℝ (Fin 2) | y 0 < 0 ∨ (y 0 = 0 ∧ y 1 ≤ 0)} := by
  let F : Set (EuclideanSpace ℝ (Fin 2)) := {y | y 0 < 0 ∨ (y 0 = 0 ∧ y 1 ≤ 0)}
  have hF := isFlagHalfspaceAt_planar_witness
  have hmass : (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))).real F = 1 := by
    rw [Measure.real, Measure.dirac_apply' 0 hF.measurableSet,
      Set.indicator_of_mem (mem_self_of_isFlagHalfspaceAt hF), Pi.one_apply, ENNReal.toReal_one]
  exact ⟨hF, hmass.trans halfspaceDepth_dirac_zero_self.symm⟩

/-- Concrete minimizing flag halfspace witness for `Measure.dirac 0` at `(1, 0)` in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isMinimizingFlagHalfspace_dirac_zero_single :
    IsMinimizingFlagHalfspace (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2)))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      {y : EuclideanSpace ℝ (Fin 2) | 1 < y 0 ∨ (y 0 = 1 ∧ 0 ≤ y 1)} := by
  let x₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let F₁ : Set (EuclideanSpace ℝ (Fin 2)) := {y | 1 < y 0 ∨ (y 0 = 1 ∧ 0 ≤ y 1)}
  let b_neg := planarFlagBasis.map (LinearIsometryEquiv.neg ℝ)
  have heq := planar_flag_eq_of_sign x₁ b_neg (-1) (Or.inr rfl)
    (fun z ↦ by simp [b_neg, planarFlagBasis_eq ⟨0, _⟩ 0 rfl, inner_neg_right,
      EuclideanSpace.inner_single_right])
    (fun z ↦ by simp [b_neg, planarFlagBasis_eq ⟨1, _⟩ 1 rfl, inner_neg_right,
      EuclideanSpace.inner_single_right])
  have hset : F₁ = {y : EuclideanSpace ℝ (Fin 2) | (-1) * (y 0 - x₁ 0) < 0 ∨
      (y 0 = x₁ 0 ∧ (-1) * (y 1 - x₁ 1) ≤ 0)} := by
    ext y
    simp only [F₁, x₁, Set.mem_ofPred_eq, PiLp.single_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
    constructor <;> rintro (hy0 | ⟨hy0, hy1⟩) <;>
      [exact Or.inl (by linarith); exact Or.inr ⟨hy0, by linarith⟩;
       exact Or.inl (by linarith); exact Or.inr ⟨hy0, by linarith⟩]
  have hF₁ : IsFlagHalfspaceAt x₁ F₁ := by
    rw [hset, heq]; exact isFlagHalfspaceAt_flagHalfspaceOfBasis x₁ b_neg
  have hx₁_ne : x₁ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [x₁] at h0
  have hmass : (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))).real F₁ = 0 := by
    rw [Measure.real, Measure.dirac_apply' 0 hF₁.measurableSet,
      Set.indicator_of_notMem (by simp [F₁] : (0 : EuclideanSpace ℝ (Fin 2)) ∉ F₁),
      ENNReal.toReal_zero]
  exact ⟨hF₁, hmass.trans (halfspaceDepth_dirac_zero_of_ne hx₁_ne).symm⟩

end PlanarWitnesses

end PaperLib.ProbabilityTheory

end
