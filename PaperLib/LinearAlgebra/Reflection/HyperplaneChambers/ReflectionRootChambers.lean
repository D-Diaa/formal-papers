module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Basic

/-!
# Finite Euclidean Reflection Systems, Weyl Chambers, and Word Length

This module develops the general theory of finite Euclidean reflection systems in a real inner
product space `E` under standard Lean axioms, covering both crystallographic root systems and
non-crystallographic finite reflection groups such as the dihedral systems `I_2(m)`.

## Main Declarations

* `LinearAlgebra.JordanIBNReflection.rootReflection`: orthogonal reflection across `(ℝ ∙ α)ᗮ`.
* `LinearAlgebra.JordanIBNReflection.IsFiniteReflectionSystem` and
  `LinearAlgebra.JordanIBNReflection.FiniteReflectionSystem`: finite reduced reflection systems
  as subtypes of `Finset E`, with reflection group `reflectionGroup`.
* `LinearAlgebra.JordanIBNReflection.FiniteReflectionSystem.IsRegular`, `exists_isRegular`,
  `posRoots`, `weylChamber`, `simpleRoots`: regular vectors, positive root systems, open convex
  Weyl chambers, and indecomposable simple roots (obtuse angles, linear independence, uniqueness,
  and equivariance).
* `LinearAlgebra.JordanIBNReflection.simpleRoots_generate_reflectionGroup`: transitivity of the
  simple reflection group on positive systems and generation of `reflectionGroup`.
* `LinearAlgebra.JordanIBNReflection.FiniteReflectionSystem.separatedPositiveRoots`,
  `reflectionLength`, `deletion_condition`,
  `LinearAlgebra.JordanIBNReflection.length_eq_separatedPositiveRoots_card`,
  `existsUnique_reflectionGroup_posRoots_eq`, `longestElement`: inversion sets, deletion
  condition, word-length identity, simple transitivity on Weyl chambers, and longest element `w_0`.
* `LinearAlgebra.JordanIBNReflection.dihedralSystem`, `typeASystem`, `typeBSystem`: explicit
  families and concrete rank-two witnesses `I_2(5)`, `A_2`, and `B_2`.
-/

public section
namespace LinearAlgebra.JordanIBNReflection
open Real
open scoped RealInnerProductSpace
universe u
section RootReflection
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Orthogonal reflection across the hyperplane `(ℝ ∙ α)ᗮ` orthogonal to `α`. -/
noncomputable def rootReflection (α : E) : E ≃ₗᵢ[ℝ] E := (Submodule.span ℝ {α})ᗮ.reflection
/-- Defining equation of `rootReflection`. -/
theorem rootReflection_def (α : E) : rootReflection α = (Submodule.span ℝ {α})ᗮ.reflection := by rfl
/-- Explicit Euclidean reflection formula `s_α(x) = x - (2 ⟪α, x⟫ / ‖α‖²) α`. -/
theorem rootReflection_apply (α x : E) : rootReflection α x = x - (2 * ⟪α, x⟫ / ‖α‖ ^ 2) • α := by
  rw [rootReflection_def, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply, neg_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  simp [mul_div_assoc]
/-- Reflecting a vector across its own orthogonal hyperplane negates it. -/
@[simp] theorem rootReflection_self (α : E) :
    rootReflection α α = -α := Submodule.reflection_orthogonalComplement_singleton_eq_neg α
/-- Every root reflection is an involution. -/
theorem rootReflection_involutive (α : E) :
    Function.Involutive (rootReflection α) := Submodule.reflection_involutive _
/-- Applying the same root reflection twice returns the original vector. -/
@[simp] theorem rootReflection_apply_self (α x : E) :
    rootReflection α (rootReflection α x) = x := Submodule.reflection_reflection _ x
/-- The inverse linear isometry of `rootReflection α` is itself. -/
@[simp] theorem rootReflection_symm (α : E) :
    (rootReflection α).symm = rootReflection α := Submodule.reflection_symm
/-- The group inverse of `rootReflection α` is itself. -/
@[simp] theorem rootReflection_inv (α : E) :
    (rootReflection α)⁻¹ = rootReflection α := Submodule.reflection_inv
/-- The square of `rootReflection α` in `E ≃ₗᵢ[ℝ] E` is the identity. -/
@[simp] theorem rootReflection_mul_self (α : E) :
    rootReflection α * rootReflection α = 1 := Submodule.reflection_mul_reflection _
/-- Scaling a vector by a nonzero scalar preserves its orthogonal reflection. -/
theorem rootReflection_smul {c : ℝ} (hc : c ≠ 0) (α : E) :
    rootReflection (c • α) = rootReflection α := by
  simp only [rootReflection_def, Submodule.span_singleton_smul_eq (Ne.isUnit hc)]
/-- Reflecting across `-α` coincides with reflecting across `α`. -/
@[simp] theorem rootReflection_neg (α : E) : rootReflection (-α) = rootReflection α := by
  simpa only [neg_one_smul] using rootReflection_smul (by norm_num : (-1 : ℝ) ≠ 0) α
/-- Conjugating a root reflection by a linear isometry `w` yields `rootReflection (w α)`. -/
theorem rootReflection_conj (w : E ≃ₗᵢ[ℝ] E) (α : E) :
    w * rootReflection α * w⁻¹ = rootReflection (w α) := by
  ext x; change w (rootReflection α (w.symm x)) = rootReflection (w α) x
  rw [rootReflection_apply, rootReflection_apply, map_sub, map_smul, w.norm_map,
    ← w.inner_map_map α (w.symm x), w.apply_symm_apply]
/-- Root reflections are self-adjoint with respect to the inner product. -/
theorem inner_rootReflection_left (α x y : E) :
    ⟪rootReflection α x, y⟫ = ⟪x, rootReflection α y⟫ := by
  conv_lhs => rw [← rootReflection_apply_self α y]
  exact (rootReflection α).inner_map_map x (rootReflection α y)
/-- Inner product after applying a root reflection. -/
theorem inner_rootReflection_apply (α x y : E) :
    ⟪rootReflection α x, y⟫ = ⟪x, y⟫ - 2 * ⟪α, x⟫ * ⟪α, y⟫ / ‖α‖ ^ 2 := by
  rw [rootReflection_apply, inner_sub_left, inner_smul_left]; simp only [conj_trivial]; ring
private theorem inner_inv_left (w : E ≃ₗᵢ[ℝ] E) (x y : E) :
    ⟪w⁻¹ x, y⟫ = ⟪x, w y⟫ := ((w.inner_map_map (w.symm x) y).symm).trans (by simp)
private theorem inner_inv_right (w : E ≃ₗᵢ[ℝ] E) (x y : E) :
    ⟪x, w⁻¹ y⟫ = ⟪w x, y⟫ := by rw [real_inner_comm, inner_inv_left, real_inner_comm]
end RootReflection
section SystemDef
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Predicate asserting that `Φ : Finset E` is a finite reduced Euclidean reflection system. -/
def IsFiniteReflectionSystem (Φ : Finset E) : Prop :=
  (0 : E) ∉ Φ ∧ (∀ ⦃α : E⦄, α ∈ Φ → ∀ ⦃β : E⦄, β ∈ Φ → rootReflection α β ∈ Φ) ∧
    (∀ ⦃α : E⦄, α ∈ Φ → ∀ ⦃c : ℝ⦄, c • α ∈ Φ → c = 1 ∨ c = -1)
/-- Defining equation of `IsFiniteReflectionSystem`. -/
theorem isFiniteReflectionSystem_def (Φ : Finset E) : IsFiniteReflectionSystem Φ =
    ((0 : E) ∉ Φ ∧ (∀ ⦃α : E⦄, α ∈ Φ → ∀ ⦃β : E⦄, β ∈ Φ → rootReflection α β ∈ Φ) ∧
      (∀ ⦃α : E⦄, α ∈ Φ → ∀ ⦃c : ℝ⦄, c • α ∈ Φ → c = 1 ∨ c = -1)) := by rfl
/-- Characterization of `IsFiniteReflectionSystem`. -/
@[simp] theorem isFiniteReflectionSystem_iff {Φ : Finset E} : IsFiniteReflectionSystem Φ ↔
    (0 : E) ∉ Φ ∧ (∀ ⦃α : E⦄, α ∈ Φ → ∀ ⦃β : E⦄, β ∈ Φ → rootReflection α β ∈ Φ) ∧
      (∀ ⦃α : E⦄, α ∈ Φ → ∀ ⦃c : ℝ⦄, c • α ∈ Φ → c = 1 ∨ c = -1) := Iff.rfl
/-- Zero does not belong to a finite reflection system. -/
theorem IsFiniteReflectionSystem.zero_notMem {Φ : Finset E}
    (hΦ : IsFiniteReflectionSystem Φ) : (0 : E) ∉ Φ := hΦ.1
/-- A finite reflection system is closed under reflections across its roots. -/
theorem IsFiniteReflectionSystem.reflection_mem {Φ : Finset E}
    (hΦ : IsFiniteReflectionSystem Φ) ⦃α : E⦄ (hα : α ∈ Φ) ⦃β : E⦄ (hβ : β ∈ Φ) :
    rootReflection α β ∈ Φ := hΦ.2.1 hα hβ
/-- Reducedness of a finite reflection system. -/
theorem IsFiniteReflectionSystem.reduced {Φ : Finset E} (hΦ : IsFiniteReflectionSystem Φ)
    ⦃α : E⦄ (hα : α ∈ Φ) ⦃c : ℝ⦄ (hc : c • α ∈ Φ) : c = 1 ∨ c = -1 := hΦ.2.2 hα hc
/-- A finite reflection system is closed under negation. -/
theorem IsFiniteReflectionSystem.neg_mem {Φ : Finset E} (hΦ : IsFiniteReflectionSystem Φ)
    {α : E} (hα : α ∈ Φ) : -α ∈ Φ := by
  simpa only [rootReflection_self] using hΦ.reflection_mem hα hα
/-- The empty finset is a finite reflection system. -/
theorem isFiniteReflectionSystem_empty : IsFiniteReflectionSystem (∅ : Finset E) :=
  ⟨Finset.notMem_empty 0, fun _ h ↦ (Finset.notMem_empty _ h).elim,
    fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
end SystemDef
/-- A finite reduced Euclidean reflection system in `E`: a `Finset E` satisfying
`IsFiniteReflectionSystem`. -/
@[expose] def FiniteReflectionSystem (E : Type u) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : Type u := {Φ : Finset E // IsFiniteReflectionSystem Φ}
section SystemDef
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Conical nonnegative linear span predicate for a finite set of vectors `S`. -/
def InNonnegSpan (S : Finset E) (v : E) : Prop :=
  ∃ c : E → ℝ, (∀ α ∈ S, 0 ≤ c α) ∧ v = ∑ α ∈ S, c α • α
/-- Defining equation of `InNonnegSpan`. -/
theorem inNonnegSpan_def (S : Finset E) (v : E) :
    InNonnegSpan S v ↔ ∃ c : E → ℝ, (∀ α ∈ S, 0 ≤ c α) ∧ v = ∑ α ∈ S, c α • α := Iff.rfl
private theorem inNonnegSpan_mono {S T : Finset E} (hST : S ⊆ T) {v : E}
    (hv : InNonnegSpan S v) : InNonnegSpan T v := by
  let _ := Classical.decEq E
  rcases hv with ⟨c, hc, rfl⟩
  refine ⟨fun α ↦ if α ∈ S then c α else 0,
    fun α _ ↦ by dsimp; split_ifs with h; exacts [hc α h, le_rfl], ?_⟩
  rw [← Finset.sum_subset hST fun α _ hα ↦ by simp [hα]]
  exact Finset.sum_congr rfl fun α hα ↦ by simp [hα]
private theorem inNonnegSpan_smul_self {S : Finset E} {u : E} (hu : u ∈ S) {a : ℝ} (ha : 0 ≤ a) :
    InNonnegSpan S (a • u) := by
  let _ := Classical.decEq E; exact ⟨fun α ↦ if α = u then a else 0,
    fun α _ ↦ by dsimp; split_ifs; exacts [ha, le_rfl], by simp [hu]⟩
private theorem inNonnegSpan_add {S : Finset E} {u v : E}
    (hu : InNonnegSpan S u) (hv : InNonnegSpan S v) : InNonnegSpan S (u + v) := by
  rcases hu with ⟨c₁, hc₁, rfl⟩; rcases hv with ⟨c₂, hc₂, rfl⟩
  exact ⟨fun α ↦ c₁ α + c₂ α, fun α hα ↦ add_nonneg (hc₁ α hα) (hc₂ α hα),
    by simp_rw [add_smul, Finset.sum_add_distrib]⟩
private theorem inNonnegSpan_trans {S T : Finset E} {v : E} (hv : InNonnegSpan S v)
    (hST : ∀ α ∈ S, InNonnegSpan T α) : InNonnegSpan T v := by
  let _ := Classical.decEq E
  choose d hd hdeq using hST; rcases hv with ⟨c, hc, rfl⟩
  refine ⟨fun β ↦ ∑ α ∈ S.attach, c α.1 * d α.1 α.2 β,
    fun β hβ ↦ Finset.sum_nonneg fun α _ ↦ mul_nonneg (hc α.1 α.2) (hd α.1 α.2 β hβ), ?_⟩
  rw [← Finset.sum_attach S, Finset.sum_congr rfl fun α _ ↦ by
    calc c α.1 • α.1 = c α.1 • ∑ β ∈ T, d α.1 α.2 β • β := congrArg (c α.1 • ·) (hdeq α.1 α.2)
      _ = ∑ β ∈ T, (c α.1 * d α.1 α.2 β) • β := by simp [Finset.smul_sum, mul_smul]]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun β _ ↦ (Finset.sum_smul ..).symm
private theorem inNonnegSpan_image {S : Finset E} {v : E} (w : E ≃ₗᵢ[ℝ] E) [DecidableEq E] :
    InNonnegSpan (S.image w) (w v) ↔ InNonnegSpan S v := by
  refine ⟨fun ⟨c, hc, hv⟩ ↦ ⟨fun α ↦ c (w α), fun α hα ↦ hc _ (Finset.mem_image_of_mem w hα),
      w.injective ?_⟩, fun ⟨c, hc, hv⟩ ↦ ⟨fun β ↦ c (w.symm β), fun β hβ ↦ ?_, ?_⟩⟩
  · rw [Finset.sum_image fun _ _ _ _ h ↦ w.injective h] at hv; rw [hv, map_sum]
    exact Finset.sum_congr rfl fun α _ ↦ (map_smul w (c (w α)) α).symm
  · rcases Finset.mem_image.mp hβ with ⟨α, hα, rfl⟩; simpa using hc α hα
  · rw [Finset.sum_image fun _ _ _ _ h ↦ w.injective h, hv, map_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by simp [map_smul]
namespace FiniteReflectionSystem
/-- Construct a `FiniteReflectionSystem` from a finset satisfying `IsFiniteReflectionSystem`. -/
@[expose] def mk (roots : Finset E) (h : IsFiniteReflectionSystem roots) :
    FiniteReflectionSystem E := ⟨roots, h⟩
/-- The finite set of roots of `R`. -/
@[expose] def roots (R : FiniteReflectionSystem E) : Finset E := Subtype.val R
/-- Reduction of `(FiniteReflectionSystem.mk Φ h).roots`. -/
@[simp] theorem roots_mk (Φ : Finset E) (h : IsFiniteReflectionSystem Φ) : (mk Φ h).roots = Φ := rfl
/-- Proof that `R.roots` satisfies the finite reduced Euclidean reflection system axioms. -/
theorem isFiniteReflectionSystem (R : FiniteReflectionSystem E) :
    IsFiniteReflectionSystem R.roots := Subtype.property R
/-- Extensionality for finite reflection systems. -/
@[ext] theorem ext {R₁ R₂ : FiniteReflectionSystem E} (h : R₁.roots = R₂.roots) : R₁ = R₂ :=
  Subtype.ext h
/-- Zero is not a root. -/
theorem zero_notMem (R : FiniteReflectionSystem E) : (0 : E) ∉ R.roots :=
  R.isFiniteReflectionSystem.zero_notMem
/-- Stability under reflections across roots. -/
theorem reflection_mem (R : FiniteReflectionSystem E) ⦃α : E⦄ (hα : α ∈ R.roots)
    ⦃β : E⦄ (hβ : β ∈ R.roots) : rootReflection α β ∈ R.roots :=
  R.isFiniteReflectionSystem.reflection_mem hα hβ
/-- Reducedness: only `±1` scalar multiples of a root are roots. -/
theorem reduced (R : FiniteReflectionSystem E) ⦃α : E⦄ (hα : α ∈ R.roots)
    ⦃c : ℝ⦄ (hc : c • α ∈ R.roots) : c = 1 ∨ c = -1 := R.isFiniteReflectionSystem.reduced hα hc
/-- Every root is nonzero. -/
theorem ne_zero_of_mem {R : FiniteReflectionSystem E} {α : E} (hα : α ∈ R.roots) : α ≠ 0 :=
  fun h ↦ R.zero_notMem (h ▸ hα)
/-- Every root has strictly positive norm. -/
theorem norm_pos_of_mem {R : FiniteReflectionSystem E} {α : E} (hα : α ∈ R.roots) : 0 < ‖α‖ :=
  norm_pos_iff.mpr (R.ne_zero_of_mem hα)
/-- Every root has strictly positive self inner product. -/
theorem inner_self_pos_of_mem {R : FiniteReflectionSystem E} {α : E} (hα : α ∈ R.roots) :
    0 < ⟪α, α⟫ := real_inner_self_pos.mpr (R.ne_zero_of_mem hα)
/-- The root system is closed under negation. -/
theorem neg_mem {R : FiniteReflectionSystem E} {α : E} (hα : α ∈ R.roots) :
    -α ∈ R.roots := R.isFiniteReflectionSystem.neg_mem hα
/-- Negation preserves membership in `R.roots`. -/
@[simp] theorem neg_mem_iff {R : FiniteReflectionSystem E} {α : E} :
    -α ∈ R.roots ↔ α ∈ R.roots := ⟨fun h ↦ neg_neg α ▸ R.neg_mem h, fun h ↦ R.neg_mem h⟩
/-- The reflection group generated by reflections across all roots of `R`. -/
noncomputable def reflectionGroup (R : FiniteReflectionSystem E) : Subgroup (E ≃ₗᵢ[ℝ] E) :=
  Subgroup.closure (rootReflection '' (R.roots : Set E))
/-- Defining equation of `reflectionGroup`. -/
theorem reflectionGroup_def (R : FiniteReflectionSystem E) :
    R.reflectionGroup = Subgroup.closure (rootReflection '' (R.roots : Set E)) := by rfl
/-- Every root reflection belongs to `R.reflectionGroup`. -/
theorem rootReflection_mem_reflectionGroup {R : FiniteReflectionSystem E} {α : E}
    (hα : α ∈ R.roots) : rootReflection α ∈ R.reflectionGroup :=
  Subgroup.subset_closure ⟨α, hα, rfl⟩
/-- Every element of `R.reflectionGroup` preserves `R.roots`. -/
theorem mem_roots_of_mem_reflectionGroup {R : FiniteReflectionSystem E} {w : E ≃ₗᵢ[ℝ] E}
    (hw : w ∈ R.reflectionGroup) {α : E} (hα : α ∈ R.roots) : w α ∈ R.roots := by
  have hboth : ∀ g ∈ R.reflectionGroup, ∀ β ∈ R.roots, g β ∈ R.roots ∧ g⁻¹ β ∈ R.roots := by
    intro g hg; rw [reflectionGroup_def] at hg; induction hg using Subgroup.closure_induction with
    | mem _ h => rcases h with ⟨δ, hδ, rfl⟩; exact fun β hβ ↦
        ⟨R.reflection_mem hδ hβ, by rw [rootReflection_inv]; exact R.reflection_mem hδ hβ⟩
    | one => exact fun _ hβ ↦ ⟨hβ, hβ⟩
    | mul _ _ _ _ i₁ i₂ =>
      exact fun β hβ ↦ ⟨(i₁ _ (i₂ β hβ).1).1, by rw [mul_inv_rev]; exact (i₂ _ (i₁ β hβ).2).2⟩
    | inv _ _ ih => exact fun β hβ ↦ ⟨(ih β hβ).2, by rw [inv_inv]; exact (ih β hβ).1⟩
  exact (hboth w hw α hα).1
private theorem inv_mem_roots_of_mem_reflectionGroup {R : FiniteReflectionSystem E}
    {w : E ≃ₗᵢ[ℝ] E} (hw : w ∈ R.reflectionGroup) {α : E} (hα : α ∈ R.roots) : w⁻¹ α ∈ R.roots :=
  R.mem_roots_of_mem_reflectionGroup (R.reflectionGroup.inv_mem hw) hα
/-- An element of `R.reflectionGroup` fixing every root is the identity. -/
theorem reflectionGroup_faithful_on_roots {R : FiniteReflectionSystem E} {w : E ≃ₗᵢ[ℝ] E}
    (hw : w ∈ R.reflectionGroup) (hfix : ∀ α ∈ R.roots, w α = α) : w = 1 := by
  set S : Submodule ℝ E := Submodule.span ℝ (R.roots : Set E)
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ R.roots.finite_toSet
  have : CompleteSpace S := FiniteDimensional.completeSpace ℝ S
  have hspan : ∀ u ∈ S, w u = u := fun u hu ↦ by
    induction hu using Submodule.span_induction with
    | mem α hα => exact hfix α hα | zero => exact map_zero w
    | add _ _ _ _ hx hy => rw [map_add, hx, hy] | smul c _ _ hx => rw [map_smul, hx]
  have horth : ∀ v ∈ Sᗮ, ∀ g ∈ R.reflectionGroup, g v = v := fun v hv g hg ↦ by
    rw [reflectionGroup_def] at hg; induction hg using Subgroup.closure_induction with
    | mem _ h => rcases h with ⟨α, hα, rfl⟩; rw [rootReflection_apply,
        (S.mem_orthogonal v).mp hv α (Submodule.subset_span hα)]; simp
    | one => rfl | mul x y _ _ ih₁ ih₂ => change x (y v) = v; rw [ih₂, ih₁]
    | inv g _ ih => calc g⁻¹ v = g.symm (g v) := by rw [ih]; rfl
      _ = v := g.symm_apply_apply v
  ext x; obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp (by
    rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial : x ∈ S ⊔ Sᗮ)
  change w (u + v) = u + v; rw [map_add, hspan u hu, horth v hv w hw]
/-- A vector `γ : E` is regular for `R` if it is not orthogonal to any root. -/
def IsRegular (R : FiniteReflectionSystem E) (γ : E) : Prop := ∀ α ∈ R.roots, ⟪α, γ⟫ ≠ 0
/-- Defining equation of `IsRegular`. -/
theorem isRegular_def (R : FiniteReflectionSystem E) (γ : E) :
    R.IsRegular γ ↔ ∀ α ∈ R.roots, ⟪α, γ⟫ ≠ 0 := Iff.rfl
/-- Negating a regular vector preserves regularity. -/
theorem isRegular_neg {R : FiniteReflectionSystem E} {γ : E} (hγ : R.IsRegular γ) :
    R.IsRegular (-γ) := fun α hα ↦ by rw [inner_neg_right, neg_ne_zero]; exact hγ α hα
/-- Elements of `R.reflectionGroup` preserve regularity. -/
theorem isRegular_map_of_mem_reflectionGroup {R : FiniteReflectionSystem E}
    {w : E ≃ₗᵢ[ℝ] E} (hw : w ∈ R.reflectionGroup) {γ : E} (hγ : R.IsRegular γ) :
    R.IsRegular (w γ) := fun α hα ↦ by
  rw [← inner_inv_left]; exact hγ (w⁻¹ α) (R.inv_mem_roots_of_mem_reflectionGroup hw hα)
/-- Existence of a regular vector avoiding all finitely many root hyperplanes. -/
theorem exists_isRegular (R : FiniteReflectionSystem E) : ∃ γ : E, R.IsRegular γ := by
  classical
  suffices h : ∀ s : Finset E, (0 : E) ∉ s → ∃ γ : E, ∀ α ∈ s, ⟪α, γ⟫ ≠ 0 from
    h R.roots R.zero_notMem
  intro s; induction s using Finset.induction_on with
  | empty => exact fun _ ↦ ⟨0, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | insert α s _ ih =>
    intro h0; obtain ⟨v, hv⟩ := ih fun h ↦ h0 (Finset.mem_insert_of_mem h)
    have hα0 : α ≠ 0 := fun h ↦ h0 (h ▸ Finset.mem_insert_self α s)
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
      ((insert α s).image fun β : E ↦ -(⟪β, v⟫ / ⟪β, α⟫))
    refine ⟨v + t • α, fun β hβ hzero ↦ ht ?_⟩; rw [inner_add_right, inner_smul_right] at hzero
    by_cases hβα : ⟪β, α⟫ = 0
    · rw [hβα, mul_zero, add_zero] at hzero; exact (Finset.mem_insert.mp hβ).elim
        (fun h ↦ (hα0 (inner_self_eq_zero.mp (h ▸ hβα))).elim) (fun h ↦ (hv β h hzero).elim)
    · exact Finset.mem_image.mpr ⟨β, hβ, by field_simp [hβα]; linarith⟩
/-- The positive root system determined by `γ`. -/
noncomputable def posRoots (R : FiniteReflectionSystem E) (γ : E) : Finset E :=
  R.roots.filter fun α ↦ 0 < ⟪α, γ⟫
/-- Defining equation of `posRoots`. -/
theorem posRoots_def (R : FiniteReflectionSystem E) (γ : E) :
    R.posRoots γ = R.roots.filter fun α ↦ 0 < ⟪α, γ⟫ := by rfl
/-- Membership criterion for `posRoots`. -/
@[simp] theorem mem_posRoots {R : FiniteReflectionSystem E} {γ α : E} :
    α ∈ R.posRoots γ ↔ α ∈ R.roots ∧ 0 < ⟪α, γ⟫ := by rw [posRoots_def, Finset.mem_filter]
/-- Positive roots are roots. -/
theorem posRoots_subset (R : FiniteReflectionSystem E) (γ : E) : R.posRoots γ ⊆ R.roots :=
  fun _ h ↦ (mem_posRoots.mp h).1
private theorem neg_mem_posRoots_iff {R : FiniteReflectionSystem E} {γ : E}
    (hγ : R.IsRegular γ) {α : E} (hα : α ∈ R.roots) : -α ∈ R.posRoots γ ↔ α ∉ R.posRoots γ := by
  rw [mem_posRoots, mem_posRoots, inner_neg_left]
  refine ⟨fun ⟨_, hn⟩ ⟨_, hp⟩ ↦ by linarith, fun hnot ↦ ⟨R.neg_mem hα, ?_⟩⟩
  have := lt_of_le_of_ne (not_lt.mp fun h ↦ hnot ⟨hα, h⟩) (hγ α hα); linarith
/-- `R.posRoots γ` and its negation `-(R.posRoots γ)` are disjoint. -/
theorem posRoots_disjoint_neg (R : FiniteReflectionSystem E) (γ : E) [DecidableEq E] :
    Disjoint (R.posRoots γ) ((R.posRoots γ).image (-·)) := by
  rw [Finset.disjoint_left]; intro α hα hneg; rcases Finset.mem_image.mp hneg with ⟨β, hβ, rfl⟩
  have h1 := (mem_posRoots.mp hα).2; have h2 := (mem_posRoots.mp hβ).2
  rw [inner_neg_left] at h1; linarith
/-- For regular `γ`, `R.roots` is the union of `R.posRoots γ` and `-(R.posRoots γ)`. -/
theorem posRoots_union_neg {R : FiniteReflectionSystem E} {γ : E} (hγ : R.IsRegular γ)
    [DecidableEq E] : R.posRoots γ ∪ (R.posRoots γ).image (-·) = R.roots := by
  ext α; rw [Finset.mem_union, Finset.mem_image, mem_posRoots]; constructor
  · rintro (⟨hα, _⟩ | ⟨_, hβ, rfl⟩); exacts [hα, R.neg_mem (mem_posRoots.mp hβ).1]
  · intro hα; by_cases hp : 0 < ⟪α, γ⟫; · exact Or.inl ⟨hα, hp⟩
    · exact Or.inr ⟨-α, (R.neg_mem_posRoots_iff hγ hα).mpr fun h ↦ hp (mem_posRoots.mp h).2,
        neg_neg α⟩
/-- For regular `γ`, `R.roots` has twice as many elements as `R.posRoots γ`. -/
theorem two_mul_card_posRoots {R : FiniteReflectionSystem E} {γ : E} (hγ : R.IsRegular γ) :
    2 * (R.posRoots γ).card = R.roots.card := by
  classical
  have hunion := congrArg Finset.card (R.posRoots_union_neg hγ)
  rw [Finset.card_union_of_disjoint (R.posRoots_disjoint_neg γ),
    Finset.card_image_of_injective _ neg_injective, ← two_mul] at hunion; exact hunion
/-- Positive roots of `-γ` are the negations of positive roots of `γ`. -/
theorem posRoots_neg_eq (R : FiniteReflectionSystem E) (γ : E) [DecidableEq E] :
    R.posRoots (-γ) = (R.posRoots γ).image (-·) := by
  ext α; rw [mem_posRoots, Finset.mem_image]; constructor
  · rintro ⟨hα, hp⟩; exact ⟨-α, mem_posRoots.mpr ⟨R.neg_mem hα, by simpa using hp⟩, neg_neg α⟩
  · rintro ⟨β, hβ, rfl⟩; rw [mem_posRoots] at hβ; exact ⟨R.neg_mem hβ.1, by simpa using hβ.2⟩
/-- The open Weyl chamber determined by `γ`. -/
def weylChamber (R : FiniteReflectionSystem E) (γ : E) : Set E :=
  {v : E | ∀ α ∈ R.posRoots γ, 0 < ⟪α, v⟫}
/-- Defining equation of `weylChamber`. -/
theorem weylChamber_def (R : FiniteReflectionSystem E) (γ : E) :
    R.weylChamber γ = {v : E | ∀ α ∈ R.posRoots γ, 0 < ⟪α, v⟫} := by rfl
/-- Membership criterion for `weylChamber`. -/
@[simp] theorem mem_weylChamber {R : FiniteReflectionSystem E} {γ v : E} :
    v ∈ R.weylChamber γ ↔ ∀ α ∈ R.posRoots γ, 0 < ⟪α, v⟫ := Iff.rfl
/-- Every vector belongs to its own Weyl chamber. -/
theorem mem_weylChamber_self (R : FiniteReflectionSystem E) (γ : E) : γ ∈ R.weylChamber γ :=
  fun _ hα ↦ (mem_posRoots.mp hα).2
/-- Every vector in the Weyl chamber of a regular vector is regular. -/
theorem isRegular_of_mem_weylChamber {R : FiniteReflectionSystem E} {γ : E}
    (hγ : R.IsRegular γ) {v : E} (hv : v ∈ R.weylChamber γ) : R.IsRegular v := fun α hα ↦ by
  by_cases hp : α ∈ R.posRoots γ; · exact (mem_weylChamber.mp hv α hp).ne'
  · simpa [inner_neg_left] using
      (mem_weylChamber.mp hv (-α) ((R.neg_mem_posRoots_iff hγ hα).mpr hp)).ne'
/-- Every Weyl chamber is convex. -/
theorem weylChamber_convex (R : FiniteReflectionSystem E) (γ : E) :
    Convex ℝ (R.weylChamber γ) := fun x hx y hy a b ha hb _ α hα ↦ by
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  rcases eq_or_lt_of_le ha with rfl | _ <;> nlinarith [hx α hα, hy α hα]
/-- Every Weyl chamber is open. -/
theorem weylChamber_isOpen (R : FiniteReflectionSystem E) (γ : E) : IsOpen (R.weylChamber γ) := by
  rw [show R.weylChamber γ = ⋂ α ∈ R.posRoots γ, {v : E | 0 < ⟪α, v⟫} by ext; simp]
  exact isOpen_biInter_finset fun _ _ ↦
    isOpen_lt continuous_const (continuous_const.inner continuous_id)
/-- Any vector in the Weyl chamber of a regular vector defines the same positive roots. -/
theorem posRoots_eq_of_mem_weylChamber {R : FiniteReflectionSystem E} {γ : E}
    (hγ : R.IsRegular γ) {v : E} (hv : v ∈ R.weylChamber γ) : R.posRoots v = R.posRoots γ := by
  ext α; rw [mem_posRoots]
  refine ⟨?_, fun hα ↦ ⟨R.posRoots_subset γ hα, mem_weylChamber.mp hv α hα⟩⟩
  rintro ⟨hα, _⟩; by_contra hnot
  have hvneg := mem_weylChamber.mp hv (-α) ((R.neg_mem_posRoots_iff hγ hα).mpr hnot)
  rw [inner_neg_left] at hvneg; linarith
/-- Weyl chambers depend only on the positive root system. -/
theorem weylChamber_eq_of_posRoots_eq {R : FiniteReflectionSystem E} {γ₁ γ₂ : E}
    (h : R.posRoots γ₁ = R.posRoots γ₂) : R.weylChamber γ₁ = R.weylChamber γ₂ := by ext v; simp [h]
/-- Action of `R.reflectionGroup` on Weyl chambers. -/
theorem weylChamber_image_of_mem_reflectionGroup {R : FiniteReflectionSystem E}
    {w : E ≃ₗᵢ[ℝ] E} (hw : w ∈ R.reflectionGroup) (γ : E) :
    w '' R.weylChamber γ = R.weylChamber (w γ) := by
  ext v; simp only [Set.mem_image, mem_weylChamber]
  refine ⟨?_, fun hv ↦ ⟨w⁻¹ v, fun α hα ↦ ?_, w.apply_symm_apply v⟩⟩
  · rintro ⟨u, hu, rfl⟩ α hα; rw [mem_posRoots] at hα; rw [← inner_inv_left]
    exact hu (w⁻¹ α) (mem_posRoots.mpr
      ⟨R.inv_mem_roots_of_mem_reflectionGroup hw hα.1, by rw [inner_inv_left]; exact hα.2⟩)
  · rw [mem_posRoots] at hα; rw [inner_inv_right]
    exact hv (w α) (mem_posRoots.mpr
      ⟨R.mem_roots_of_mem_reflectionGroup hw hα.1, by simpa only [w.inner_map_map] using hα.2⟩)
/-- The indecomposable simple roots determined by `γ`. -/
noncomputable def simpleRoots (R : FiniteReflectionSystem E) (γ : E) : Finset E :=
  let _ := Classical.decEq E; let _ := Classical.propDecidable
  (R.posRoots γ).filter fun α ↦ ¬ InNonnegSpan ((R.posRoots γ).erase α) α
/-- Defining equation of `simpleRoots`. -/
theorem simpleRoots_def (R : FiniteReflectionSystem E) (γ : E) [DecidableEq E] :
    R.simpleRoots γ = @Finset.filter E (fun α ↦ ¬ InNonnegSpan ((R.posRoots γ).erase α) α)
      (Classical.decPred _) (R.posRoots γ) := by
  unfold simpleRoots; convert rfl
/-- Membership criterion for `simpleRoots`. -/
@[simp] theorem mem_simpleRoots {R : FiniteReflectionSystem E} {γ α : E} [DecidableEq E] :
    α ∈ R.simpleRoots γ ↔ α ∈ R.posRoots γ ∧ ¬ InNonnegSpan ((R.posRoots γ).erase α) α := by
  rw [simpleRoots_def]
  exact @Finset.mem_filter E (fun β ↦ ¬ InNonnegSpan ((R.posRoots γ).erase β) β)
    (Classical.decPred _) (R.posRoots γ) α
/-- Simple roots are positive roots. -/
theorem simpleRoots_subset_posRoots (R : FiniteReflectionSystem E) (γ : E) :
    R.simpleRoots γ ⊆ R.posRoots γ :=
  let _ := Classical.decEq E; fun _ h ↦ (mem_simpleRoots.mp h).1
/-- Simple roots are roots. -/
theorem simpleRoots_subset_roots (R : FiniteReflectionSystem E) (γ : E) :
    R.simpleRoots γ ⊆ R.roots := fun _ h ↦ R.posRoots_subset γ (R.simpleRoots_subset_posRoots γ h)
/-- Simple roots depend only on the positive root system. -/
theorem simpleRoots_eq_of_posRoots_eq {R : FiniteReflectionSystem E} {γ₁ γ₂ : E}
    (h : R.posRoots γ₁ = R.posRoots γ₂) : R.simpleRoots γ₁ = R.simpleRoots γ₂ := by
  let _ := Classical.decEq E; ext α; simp only [mem_simpleRoots, h]
/-- Every positive root is a nonnegative linear combination of simple roots. -/
theorem posRoots_subset_inNonnegSpan_simpleRoots {R : FiniteReflectionSystem E} {γ : E} :
    ∀ β ∈ R.posRoots γ, InNonnegSpan (R.simpleRoots γ) β := by
  classical
  let Φp := R.posRoots γ
  obtain ⟨S, hScand, hmin⟩ := Finset.exists_min_image
    (Φp.powerset.filter fun S ↦ ∀ β ∈ Φp, InNonnegSpan S β) Finset.card
    ⟨Φp, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),
      fun _ hβ ↦ by simpa using inNonnegSpan_smul_self hβ zero_le_one⟩⟩
  obtain ⟨hSsub, hSspan⟩ := Finset.mem_filter.mp hScand; rw [Finset.mem_powerset] at hSsub
  have hSsimple : S ⊆ R.simpleRoots γ := fun α hαS ↦ by
    rw [mem_simpleRoots]; refine ⟨hSsub hαS, fun ⟨a, ha, haeq⟩ ↦ ?_⟩
    choose b hb hbeq using fun δ (hδ : δ ∈ Φp.erase α) ↦ hSspan δ (Finset.mem_of_mem_erase hδ)
    let c : E → ℝ := fun β ↦ ∑ δ ∈ (Φp.erase α).attach, a δ.1 * b δ.1 δ.2 β
    have hc : ∀ β ∈ S, 0 ≤ c β := fun β hβ ↦
      Finset.sum_nonneg fun δ _ ↦ mul_nonneg (ha δ.1 δ.2) (hb δ.1 δ.2 β hβ)
    have hceq : α = ∑ β ∈ S, c β • β := by
      rw [haeq, ← Finset.sum_attach (Φp.erase α)]
      calc ∑ δ ∈ (Φp.erase α).attach, a δ.1 • δ.1
          = ∑ δ ∈ (Φp.erase α).attach, ∑ β ∈ S, (a δ.1 * b δ.1 δ.2 β) • β :=
              Finset.sum_congr rfl fun δ _ ↦ by
                conv_lhs => arg 2; rw [hbeq δ.1 δ.2]
                rw [Finset.smul_sum]; simp [mul_smul]
        _ = ∑ β ∈ S, c β • β := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun β _ ↦ (Finset.sum_smul ..).symm
    by_cases hcα : c α < 1
    · have h1 : 0 < 1 - c α := sub_pos.mpr hcα
      have hαer : InNonnegSpan (S.erase α) α := by
        refine ⟨fun β ↦ c β / (1 - c α),
          fun β hβ ↦ div_nonneg (hc β (Finset.mem_of_mem_erase hβ)) h1.le, ?_⟩
        have hsub : (1 - c α) • α = ∑ β ∈ S.erase α, c β • β := by
          have hsp := hceq; rw [← Finset.add_sum_erase S _ hαS] at hsp
          rw [sub_smul, one_smul]; exact (eq_sub_of_add_eq' hsp.symm).symm
        calc α = (1 - c α)⁻¹ • ((1 - c α) • α) := (inv_smul_smul₀ h1.ne' α).symm
          _ = ∑ β ∈ S.erase α, (c β / (1 - c α)) • β := by
              rw [hsub, Finset.smul_sum]
              exact Finset.sum_congr rfl fun β _ ↦ by rw [smul_smul, div_eq_inv_mul]
      exact not_lt_of_ge (hmin _ (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset α S).trans hSsub), fun β hβ ↦
          inNonnegSpan_trans (hSspan β hβ) fun δ hδ ↦ if h : δ = α then h ▸ hαer else by
            simpa using inNonnegSpan_smul_self (Finset.mem_erase.mpr ⟨h, hδ⟩) zero_le_one⟩))
        (Finset.card_erase_lt_of_mem hαS)
    · push Not at hcα
      have hinner : ⟪α, γ⟫ = c α * ⟪α, γ⟫ + ∑ β ∈ S.erase α, c β * ⟪β, γ⟫ := by
        conv_lhs => rw [hceq, ← Finset.add_sum_erase S _ hαS]
        simp [inner_add_left, inner_smul_left, sum_inner]
      have hαp : 0 < ⟪α, γ⟫ := (mem_posRoots.mp (hSsub hαS)).2
      have hnn : ∀ β ∈ S.erase α, 0 ≤ c β * ⟪β, γ⟫ := fun β hβ ↦ mul_nonneg
        (hc β (Finset.mem_of_mem_erase hβ))
        (mem_posRoots.mp (hSsub (Finset.mem_of_mem_erase hβ))).2.le
      have hc_er : ∀ β ∈ S.erase α, c β = 0 := fun β hβ ↦ (mul_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp (by have := Finset.sum_nonneg hnn; nlinarith) β
          hβ)).resolve_right (mem_posRoots.mp (hSsub (Finset.mem_of_mem_erase hβ))).2.ne'
      obtain ⟨δ, _, hδpos⟩ : ∃ δ ∈ (Φp.erase α).attach, 0 < a δ.1 * b δ.1 δ.2 α := by
        by_contra! hall; linarith [Finset.sum_nonpos hall]
      have haδ : 0 < a δ.1 := pos_of_mul_pos_left hδpos (hb δ.1 δ.2 α hαS)
      have hbδ : 0 < b δ.1 δ.2 α := pos_of_mul_pos_right hδpos (ha δ.1 δ.2)
      have hb0 : ∀ β ∈ S.erase α, b δ.1 δ.2 β = 0 := fun β hβ ↦ (mul_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun η _ ↦ mul_nonneg (ha η.1 η.2)
          (hb η.1 η.2 β (Finset.mem_of_mem_erase hβ))).mp (hc_er β hβ) δ
          (Finset.mem_attach _ _))).resolve_left haδ.ne'
      have hδeq : δ.1 = b δ.1 δ.2 α • α := (hbeq δ.1 δ.2).trans <| by
        rw [← Finset.add_sum_erase S _ hαS,
          Finset.sum_eq_zero fun β hβ ↦ by rw [hb0 β hβ, zero_smul], add_zero]
      rcases R.reduced (R.posRoots_subset γ (hSsub hαS))
        (hδeq ▸ R.posRoots_subset γ (Finset.mem_of_mem_erase δ.2)) with h1 | _
      · exact (Finset.mem_erase.mp δ.2).1 (by rw [hδeq, h1, one_smul])
      · linarith
  exact fun β hβ ↦ inNonnegSpan_mono hSsimple (hSspan β hβ)
/-- Distinct simple roots form an obtuse or right angle: `⟪α, β⟫ ≤ 0`. -/
theorem inner_le_zero_of_mem_simpleRoots {R : FiniteReflectionSystem E} {γ : E}
    (hγ : R.IsRegular γ) :
    ∀ ⦃α β : E⦄, α ∈ R.simpleRoots γ → β ∈ R.simpleRoots γ → α ≠ β → ⟪α, β⟫ ≤ 0 := by
  classical
  intro α β hα hβ hne; by_contra! hpos
  have hαr := R.simpleRoots_subset_roots γ hα; have hβr := R.simpleRoots_subset_roots γ hβ
  let c : ℝ := 2 * ⟪α, β⟫ / ‖α‖ ^ 2
  have hc : 0 < c := div_pos (by linarith) (sq_pos_of_pos (R.norm_pos_of_mem hαr))
  set δ : E := rootReflection α β; have hδeq : δ = β - c • α := rootReflection_apply α β
  by_cases hδp : δ ∈ R.posRoots γ
  · have hδne : δ ≠ β := fun h ↦
      (smul_ne_zero hc.ne' (R.ne_zero_of_mem hαr)) (sub_eq_self.mp (h ▸ hδeq.symm))
    have hsp := inNonnegSpan_add (inNonnegSpan_smul_self (Finset.mem_erase.mpr ⟨hδne, hδp⟩)
      zero_le_one) (inNonnegSpan_smul_self
        (Finset.mem_erase.mpr ⟨hne, R.simpleRoots_subset_posRoots γ hα⟩) hc.le)
    rw [show (1 : ℝ) • δ + c • α = β by rw [one_smul, hδeq, sub_add_cancel]] at hsp
    exact (mem_simpleRoots.mp hβ).2 hsp
  · have hmδp : -δ ∈ R.posRoots γ := (R.neg_mem_posRoots_iff hγ (R.reflection_mem hαr hβr)).mpr hδp
    have hmδne : -δ ≠ α := fun h ↦ hne <| by
      simpa [δ] using (congrArg (rootReflection α) (neg_eq_iff_eq_neg.mp h)).symm
    have hsp := inNonnegSpan_add (inNonnegSpan_smul_self (Finset.mem_erase.mpr
      ⟨hne.symm, R.simpleRoots_subset_posRoots γ hβ⟩) (inv_nonneg.mpr hc.le))
      (inNonnegSpan_smul_self (Finset.mem_erase.mpr ⟨hmδne, hmδp⟩) (inv_nonneg.mpr hc.le))
    rw [show c⁻¹ • β + c⁻¹ • (-δ) = α by
      rw [hδeq, neg_sub, ← smul_add, add_sub_cancel, inv_smul_smul₀ hc.ne']] at hsp
    exact (mem_simpleRoots.mp hα).2 hsp
/-- Simple roots are linearly independent over `ℝ`. -/
theorem linearIndependent_simpleRoots {R : FiniteReflectionSystem E} {γ : E}
    (hγ : R.IsRegular γ) : LinearIndependent ℝ (fun α : R.simpleRoots γ ↦ (α : E)) := by
  refine Fintype.linearIndependent_iff.mpr fun f hf ↦ ?_
  let p : R.simpleRoots γ → ℝ := fun α ↦ max (f α) 0
  let q : R.simpleRoots γ → ℝ := fun α ↦ max (-f α) 0
  have hp : ∀ α, 0 ≤ p α := fun _ ↦ le_max_right _ _
  have hq : ∀ α, 0 ≤ q α := fun _ ↦ le_max_right _ _
  have hsub : ∀ α, f α = p α - q α := fun α ↦ by
    dsimp [p, q]; rcases le_total 0 (f α) with h | h <;> simp [h]
  have huv : (∑ α : R.simpleRoots γ, p α • (α : E)) = ∑ α : R.simpleRoots γ, q α • (α : E) :=
    sub_eq_zero.mp <| by simpa only [← Finset.sum_sub_distrib, ← sub_smul, ← hsub] using hf
  have hu0 : (∑ α : R.simpleRoots γ, p α • (α : E)) = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
    le_antisymm (by
      rw [← real_inner_self_eq_norm_sq]; nth_rw 2 [huv]; rw [sum_inner]
      refine Finset.sum_nonpos fun α _ ↦ ?_; rw [inner_sum]; refine Finset.sum_nonpos fun β _ ↦ ?_
      rw [inner_smul_left, inner_smul_right, conj_trivial]; by_cases hαβ : α = β
      · subst hαβ; have hpq : p α * q α = 0 := by
          dsimp [p, q]; rcases le_total 0 (f α) with h | h
          · rw [max_eq_right (by linarith : -f α ≤ 0), mul_zero]
          · rw [max_eq_right h, zero_mul]
        rw [← mul_assoc, hpq, zero_mul]
      · exact mul_nonpos_of_nonneg_of_nonpos (hp α) (mul_nonpos_of_nonneg_of_nonpos (hq β)
          (R.inner_le_zero_of_mem_simpleRoots hγ α.2 β.2 (Subtype.coe_ne_coe.mpr hαβ))))
      (sq_nonneg _)
  have hzero : ∀ (c : R.simpleRoots γ → ℝ), (∀ α, 0 ≤ c α) →
      (∑ α : R.simpleRoots γ, c α • (α : E)) = 0 → ∀ α, c α = 0 := fun c hc hsum α ↦ by
    have h0 : ∑ β : R.simpleRoots γ, c β * ⟪(β : E), γ⟫ = 0 := by
      have := congrArg (⟪·, γ⟫) hsum; rw [sum_inner, inner_zero_left] at this
      simpa only [inner_smul_left, conj_trivial] using this
    exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun β _ ↦ mul_nonneg (hc β)
      (mem_posRoots.mp (R.simpleRoots_subset_posRoots γ β.2)).2.le).mp h0 α
        (Finset.mem_univ α))).resolve_right
      (mem_posRoots.mp (R.simpleRoots_subset_posRoots γ α.2)).2.ne'
  intro α; rw [hsub α, hzero p hp hu0 α, hzero q hq (huv.symm.trans hu0) α, sub_self]
/-- Uniqueness of the simple root basis: any linearly independent subset of `R.posRoots γ`
positively spanning `R.posRoots γ` equals `R.simpleRoots γ`. -/
theorem simpleRoots_unique {R : FiniteReflectionSystem E} {γ : E}
    {S : Finset E} (hsub : S ⊆ R.posRoots γ)
    (hlin : LinearIndependent ℝ (fun α : S ↦ (α : E)))
    (hspan : ∀ β ∈ R.posRoots γ, InNonnegSpan S β) : S = R.simpleRoots γ := by
  classical
  have hsimple_sub : R.simpleRoots γ ⊆ S := fun α hα ↦ by_contra fun hnot ↦
    (mem_simpleRoots.mp hα).2 (inNonnegSpan_mono
      (fun β hβ ↦ Finset.mem_erase.mpr ⟨fun (h : β = α) ↦ hnot (h ▸ hβ), hsub hβ⟩)
      (hspan α (R.simpleRoots_subset_posRoots γ hα)))
  ext α; refine ⟨fun hα ↦ ?_, fun hα ↦ hsimple_sub hα⟩
  rcases R.posRoots_subset_inNonnegSpan_simpleRoots α (hsub hα) with ⟨c, _, hceq⟩
  let g : S → ℝ :=
    fun δ ↦ (if (δ : E) ∈ R.simpleRoots γ then c δ else 0) - (if (δ : E) = α then 1 else 0)
  have hsum_g : ∑ δ : S, g δ • (δ : E) = 0 := by
    have h1 : ∑ δ : S, (if (δ : E) ∈ R.simpleRoots γ then c δ else 0) • (δ : E) = α := by
      rw [Finset.sum_coe_sort S (fun δ ↦ (if δ ∈ R.simpleRoots γ then c δ else 0) • δ)]
      simp_rw [ite_smul, zero_smul, ← Finset.sum_filter]
      rw [show S.filter (· ∈ R.simpleRoots γ) = R.simpleRoots γ from Finset.ext fun δ ↦ by
        simp only [Finset.mem_filter]; exact ⟨(·.2), fun h ↦ ⟨hsimple_sub h, h⟩⟩, ← hceq]
    have h2 : ∑ δ : S, (if (δ : E) = α then (1 : ℝ) else 0) • (δ : E) = α := by
      rw [Finset.sum_coe_sort S (fun δ ↦ (if δ = α then (1 : ℝ) else 0) • δ)]; simp [hα]
    simp_rw [g, sub_smul, Finset.sum_sub_distrib, h1, h2, sub_self]
  have hg0 := Fintype.linearIndependent_iff.mp hlin g hsum_g ⟨α, hα⟩
  by_contra hnot; dsimp [g] at hg0
  rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim] at hg0
  norm_num at hg0
/-- Equivariance of `posRoots` under `R.reflectionGroup`. -/
theorem posRoots_map_of_mem_reflectionGroup {R : FiniteReflectionSystem E}
    {w : E ≃ₗᵢ[ℝ] E} (hw : w ∈ R.reflectionGroup) (γ : E) [DecidableEq E] :
    R.posRoots (w γ) = (R.posRoots γ).image w := by
  ext α; rw [mem_posRoots, Finset.mem_image]
  refine ⟨fun ⟨hα, hpos⟩ ↦ ⟨w⁻¹ α, mem_posRoots.mpr
    ⟨R.inv_mem_roots_of_mem_reflectionGroup hw hα, by rw [inner_inv_left]; exact hpos⟩,
      w.apply_symm_apply α⟩, ?_⟩
  rintro ⟨β, hβ, rfl⟩; rw [mem_posRoots] at hβ
  exact ⟨R.mem_roots_of_mem_reflectionGroup hw hβ.1, by simpa only [w.inner_map_map] using hβ.2⟩
private theorem image_erase_eq (w : E ≃ₗᵢ[ℝ] E) [DecidableEq E] (S : Finset E) (α : E) :
    (S.image w).erase (w α) = (S.erase α).image w := by
  ext x; simp only [Finset.mem_erase, Finset.mem_image]
  exact ⟨fun ⟨hx, y, hy, h⟩ ↦ ⟨y, ⟨fun e ↦ hx (h ▸ e ▸ rfl), hy⟩, h⟩,
    fun ⟨y, ⟨hy0, hy⟩, h⟩ ↦ ⟨fun e ↦ hy0 (w.injective (h.trans e)), y, hy, h⟩⟩
/-- Equivariance of `simpleRoots` under `R.reflectionGroup`. -/
theorem simpleRoots_map_of_mem_reflectionGroup {R : FiniteReflectionSystem E}
    {w : E ≃ₗᵢ[ℝ] E} (hw : w ∈ R.reflectionGroup) (γ : E) [DecidableEq E] :
    R.simpleRoots (w γ) = (R.simpleRoots γ).image w := by
  have hpos := R.posRoots_map_of_mem_reflectionGroup hw γ
  ext β; rw [mem_simpleRoots, hpos, Finset.mem_image, Finset.mem_image]; constructor
  · rintro ⟨⟨α, hα, rfl⟩, hirred⟩; exact ⟨α, mem_simpleRoots.mpr
      ⟨hα, fun hspan ↦ hirred (by rw [image_erase_eq, inNonnegSpan_image]; exact hspan)⟩, rfl⟩
  · rintro ⟨α, hα, rfl⟩; rw [mem_simpleRoots] at hα
    exact ⟨⟨α, hα.1, rfl⟩, fun hspan ↦ hα.2 (by rwa [image_erase_eq, inNonnegSpan_image] at hspan)⟩
/-- `rootReflection α` maps `(R.posRoots γ).erase α` into itself. -/
theorem rootReflection_mapsTo_erase_posRoots {R : FiniteReflectionSystem E} {γ : E}
    (hγ : R.IsRegular γ) {α : E} (hα : α ∈ R.simpleRoots γ) [DecidableEq E] :
    Set.MapsTo (rootReflection α) ((R.posRoots γ).erase α : Set E)
      ((R.posRoots γ).erase α : Set E) := by
  intro β hβ; rw [Finset.mem_coe, Finset.mem_erase] at hβ ⊢
  refine ⟨fun h ↦ ?_, by_contra fun hnot ↦ ?_⟩
  · have hneg : β = -α := by rw [← rootReflection_apply_self α β, h, rootReflection_self]
    have h1 := (mem_posRoots.mp hβ.2).2
    have h2 := (mem_posRoots.mp (R.simpleRoots_subset_posRoots γ hα)).2
    rw [hneg, inner_neg_left] at h1; linarith
  · have hneg : -rootReflection α β ∈ R.posRoots γ := (R.neg_mem_posRoots_iff hγ
      (R.reflection_mem (R.simpleRoots_subset_roots γ hα) (R.posRoots_subset γ hβ.2))).mpr hnot
    rcases R.posRoots_subset_inNonnegSpan_simpleRoots β hβ.2 with ⟨c, hc, hceq⟩
    rcases R.posRoots_subset_inNonnegSpan_simpleRoots _ hneg with ⟨d, hd, hdeq⟩
    let t : ℝ := 2 * ⟪α, β⟫ / ‖α‖ ^ 2
    let f : R.simpleRoots γ → ℝ := fun δ ↦ c δ.1 + d δ.1 - if δ.1 = α then t else 0
    have hsum : ∑ δ : R.simpleRoots γ, f δ • (δ : E) = 0 := by
      have h1 : ∑ δ : R.simpleRoots γ, (c δ.1 + d δ.1) • (δ : E) = t • α := by
        rw [Finset.sum_coe_sort (R.simpleRoots γ) fun δ ↦ (c δ + d δ) • δ]
        simp_rw [add_smul, Finset.sum_add_distrib, ← hceq, ← hdeq, rootReflection_apply, neg_sub]
        abel
      have h2 : ∑ δ : R.simpleRoots γ, (if δ.1 = α then t else 0) • (δ : E) = t • α := by
        rw [Finset.sum_coe_sort (R.simpleRoots γ) fun δ ↦ (if δ = α then t else 0) • δ]; simp [hα]
      simp_rw [f, sub_smul, Finset.sum_sub_distrib, h1, h2, sub_self]
    have hf0 := Fintype.linearIndependent_iff.mp (R.linearIndependent_simpleRoots hγ) f hsum
    have hc0 : ∀ δ ∈ (R.simpleRoots γ).erase α, c δ = 0 := fun δ hδ ↦ by
      have h0 := hf0 ⟨δ, Finset.mem_of_mem_erase hδ⟩; dsimp [f] at h0
      rw [ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_erase.mp hδ).1 h).elim, sub_zero] at h0
      linarith [hc δ (Finset.mem_of_mem_erase hδ), hd δ (Finset.mem_of_mem_erase hδ)]
    have hβeq : β = c α • α := by
      rw [hceq, ← Finset.add_sum_erase (R.simpleRoots γ) _ hα,
        Finset.sum_eq_zero fun δ hδ ↦ by rw [hc0 δ hδ, zero_smul], add_zero]
    rcases R.reduced (R.simpleRoots_subset_roots γ hα)
      (hβeq ▸ R.posRoots_subset γ hβ.2) with h1 | _
    · exact hβ.1 (by rw [hβeq, h1, one_smul])
    · linarith [hc α hα]
/-- Reflection across a simple root `α` maps every other positive root `β ≠ α` into
`posRoots γ`. -/
theorem rootReflection_mem_posRoots_of_mem_simpleRoots {R : FiniteReflectionSystem E} {γ : E}
    (hγ : R.IsRegular γ) {α β : E} (hα : α ∈ R.simpleRoots γ) (hβ : β ∈ R.posRoots γ)
    (hne : β ≠ α) : rootReflection α β ∈ R.posRoots γ := by
  let _ := Classical.decEq E; exact (Finset.mem_erase.mp
    (R.rootReflection_mapsTo_erase_posRoots hγ hα (Finset.mem_erase.mpr ⟨hne, hβ⟩))).2
/-- `rootReflection α` restricts to a bijection on `(R.posRoots γ).erase α`. -/
theorem rootReflection_bijOn_erase_posRoots {R : FiniteReflectionSystem E} {γ : E}
    (hγ : R.IsRegular γ) {α : E} (hα : α ∈ R.simpleRoots γ) [DecidableEq E] :
    Set.BijOn (rootReflection α) ((R.posRoots γ).erase α : Set E)
      ((R.posRoots γ).erase α : Set E) :=
  ⟨R.rootReflection_mapsTo_erase_posRoots hγ hα, (rootReflection α).injective.injOn,
    fun x hx ↦ ⟨rootReflection α x, R.rootReflection_mapsTo_erase_posRoots hγ hα hx,
      rootReflection_apply_self α x⟩⟩
/-- The subgroup generated by simple reflections associated with `γ`. -/
noncomputable def simpleReflectionGroup (R : FiniteReflectionSystem E) (γ : E) :
    Subgroup (E ≃ₗᵢ[ℝ] E) := Subgroup.closure (rootReflection '' (R.simpleRoots γ : Set E))
/-- Defining equation of `simpleReflectionGroup`. -/
theorem simpleReflectionGroup_def (R : FiniteReflectionSystem E) (γ : E) :
    R.simpleReflectionGroup γ =
      Subgroup.closure (rootReflection '' (R.simpleRoots γ : Set E)) := by rfl
/-- Every simple reflection belongs to `R.simpleReflectionGroup γ`. -/
theorem rootReflection_mem_simpleReflectionGroup {R : FiniteReflectionSystem E} {γ α : E}
    (hα : α ∈ R.simpleRoots γ) : rootReflection α ∈ R.simpleReflectionGroup γ :=
  Subgroup.subset_closure ⟨α, hα, rfl⟩
/-- `R.simpleReflectionGroup γ` is a subgroup of `R.reflectionGroup`. -/
theorem simpleReflectionGroup_le_reflectionGroup (R : FiniteReflectionSystem E) (γ : E) :
    R.simpleReflectionGroup γ ≤ R.reflectionGroup :=
  Subgroup.closure_mono (Set.image_mono (R.simpleRoots_subset_roots γ))
/-- Transitivity of `R.simpleReflectionGroup γ₁` on positive root systems. -/
theorem exists_simpleReflectionGroup_posRoots_eq {R : FiniteReflectionSystem E}
    {γ₁ γ₂ : E} (hγ₁ : R.IsRegular γ₁) (hγ₂ : R.IsRegular γ₂) [DecidableEq E] :
    ∃ w ∈ R.simpleReflectionGroup γ₁, (R.posRoots γ₂).image w = R.posRoots γ₁ := by
  have : Finite ↥R.reflectionGroup := Finite.of_injective
    (fun g : ↥R.reflectionGroup ↦ fun α : R.roots ↦
      (⟨g.1 α.1, R.mem_roots_of_mem_reflectionGroup g.2 α.2⟩ : R.roots))
    fun g₁ g₂ h ↦ Subtype.ext <| inv_mul_eq_one.mp <| R.reflectionGroup_faithful_on_roots
      (R.reflectionGroup.mul_mem (R.reflectionGroup.inv_mem g₁.2) g₂.2) fun α hα ↦ by
        have h' : g₁.1 α = g₂.1 α := congrArg (fun f : R.roots → R.roots ↦ (f ⟨α, hα⟩).1) h
        change g₁.1.symm (g₂.1 α) = α; rw [← h', g₁.1.symm_apply_apply]
  have : Finite ↥(R.simpleReflectionGroup γ₁) := Finite.of_injective _
    (Subgroup.inclusion_injective (R.simpleReflectionGroup_le_reflectionGroup γ₁))
  let _ : Fintype ↥(R.simpleReflectionGroup γ₁) := Fintype.ofFinite _
  obtain ⟨⟨w, hw⟩, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun g : ↥(R.simpleReflectionGroup γ₁) ↦ ⟪g.1 γ₂, γ₁⟫) ⟨1, Finset.mem_univ _⟩
  have hw_full := R.simpleReflectionGroup_le_reflectionGroup γ₁ hw
  have hsimple : ∀ α ∈ R.simpleRoots γ₁, 0 ≤ ⟪α, w γ₂⟫ := fun α hα ↦ by
    have hle : ⟪rootReflection α (w γ₂), γ₁⟫ ≤ ⟪w γ₂, γ₁⟫ := hmax ⟨rootReflection α * w,
      (R.simpleReflectionGroup γ₁).mul_mem (R.rootReflection_mem_simpleReflectionGroup hα) hw⟩
        (Finset.mem_univ _)
    rw [inner_rootReflection_apply] at hle; by_contra! hlt
    have hneg := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith : 2 * ⟪α, w γ₂⟫ < 0)
      (mem_posRoots.mp (R.simpleRoots_subset_posRoots γ₁ hα)).2)
      (sq_pos_of_pos (R.norm_pos_of_mem (R.simpleRoots_subset_roots γ₁ hα))); linarith
  have hwγ₂ : w γ₂ ∈ R.weylChamber γ₁ := fun β hβ ↦ by
    rcases R.posRoots_subset_inNonnegSpan_simpleRoots β hβ with ⟨c, hc, rfl⟩
    refine lt_of_le_of_ne ?_
      (R.isRegular_map_of_mem_reflectionGroup hw_full hγ₂ _ (R.posRoots_subset γ₁ hβ)).symm
    rw [sum_inner]; exact Finset.sum_nonneg fun α hα ↦ by
      rw [inner_smul_left, conj_trivial]; exact mul_nonneg (hc α hα) (hsimple α hα)
  exact ⟨w, hw, (R.posRoots_map_of_mem_reflectionGroup hw_full γ₂).symm.trans
    (R.posRoots_eq_of_mem_weylChamber hγ₁ hwγ₂)⟩
/-- Every root is conjugate under `R.simpleReflectionGroup γ` to a simple root. -/
theorem exists_simpleReflectionGroup_mem_simpleRoots {R : FiniteReflectionSystem E}
    {γ : E} (hγ : R.IsRegular γ) {β : E} (hβ : β ∈ R.roots) :
    ∃ w ∈ R.simpleReflectionGroup γ, w β ∈ R.simpleRoots γ := by
  classical
  have hpos : ∀ δ ∈ R.posRoots γ, ∃ w ∈ R.simpleReflectionGroup γ, w δ ∈ R.simpleRoots γ := by
    intro δ hδ; let O := (R.posRoots γ).filter fun η ↦ ∃ w ∈ R.simpleReflectionGroup γ, w δ = η
    obtain ⟨η, hηO, hmin⟩ := Finset.exists_min_image O (fun η ↦ ⟪η, γ⟫)
      ⟨δ, Finset.mem_filter.mpr ⟨hδ, 1, (R.simpleReflectionGroup γ).one_mem, rfl⟩⟩
    obtain ⟨hη_pos, w, hw, rfl⟩ := Finset.mem_filter.mp hηO
    rcases R.posRoots_subset_inNonnegSpan_simpleRoots (w δ) hη_pos with ⟨c, hc, hceq⟩
    have hsum_pos : 0 < ∑ α ∈ R.simpleRoots γ, c α * ⟪α, w δ⟫ := by
      have hself := R.inner_self_pos_of_mem (R.posRoots_subset γ hη_pos)
      rwa [show ⟪w δ, w δ⟫ = ∑ α ∈ R.simpleRoots γ, c α * ⟪α, w δ⟫ from by
        nth_rw 1 [hceq]; simp [sum_inner, inner_smul_left]] at hself
    obtain ⟨α, hα, hα_pos⟩ : ∃ α ∈ R.simpleRoots γ, 0 < c α * ⟪α, w δ⟫ := by
      by_contra! hall; exact not_le_of_gt hsum_pos (Finset.sum_nonpos hall)
    have hinner_pos : 0 < ⟪α, w δ⟫ := pos_of_mul_pos_right hα_pos (hc α hα)
    have heq_α : w δ = α := by_contra fun hne ↦ by
      have hsO : rootReflection α (w δ) ∈ O := Finset.mem_filter.mpr
        ⟨R.rootReflection_mem_posRoots_of_mem_simpleRoots hγ hα hη_pos hne, rootReflection α * w,
          (R.simpleReflectionGroup γ).mul_mem
            (R.rootReflection_mem_simpleReflectionGroup hα) hw, rfl⟩
      have hdrop : ⟪rootReflection α (w δ), γ⟫ < ⟪w δ, γ⟫ := by
        rw [inner_rootReflection_apply]
        have hpos_t := div_pos (mul_pos (by linarith : 0 < 2 * ⟪α, w δ⟫)
          (mem_posRoots.mp (R.simpleRoots_subset_posRoots γ hα)).2)
          (sq_pos_of_pos (R.norm_pos_of_mem (R.simpleRoots_subset_roots γ hα))); linarith
      exact not_lt_of_ge (hmin _ hsO) hdrop
    exact ⟨w, hw, heq_α ▸ hα⟩
  by_cases hβp : β ∈ R.posRoots γ; · exact hpos β hβp
  · obtain ⟨w, hw, hα⟩ := hpos (-β) ((R.neg_mem_posRoots_iff hγ hβ).mpr hβp)
    refine ⟨rootReflection (w (-β)) * w, (R.simpleReflectionGroup γ).mul_mem
      (R.rootReflection_mem_simpleReflectionGroup hα) hw, ?_⟩
    change rootReflection (w (-β)) (w β) ∈ R.simpleRoots γ
    rw [show w β = -(w (-β)) by rw [map_neg, neg_neg], map_neg, rootReflection_self, neg_neg]
    exact hα
/-- Humphreys's generation theorem: simple reflections generate `R.reflectionGroup`. -/
theorem simpleRoots_generate_reflectionGroup (R : FiniteReflectionSystem E) {γ : E}
    (hγ : R.IsRegular γ) : R.simpleReflectionGroup γ = R.reflectionGroup := by
  refine le_antisymm (R.simpleReflectionGroup_le_reflectionGroup γ) ?_
  rw [reflectionGroup_def, Subgroup.closure_le]; rintro _ ⟨β, hβ, rfl⟩
  obtain ⟨w, hw, hα⟩ := R.exists_simpleReflectionGroup_mem_simpleRoots hγ hβ
  rw [show rootReflection β = w⁻¹ * rootReflection (w β) * w by
    rw [← rootReflection_conj w β]; simp [mul_assoc]]
  exact (R.simpleReflectionGroup γ).mul_mem ((R.simpleReflectionGroup γ).mul_mem
    ((R.simpleReflectionGroup γ).inv_mem hw) (R.rootReflection_mem_simpleReflectionGroup hα)) hw
/-- The positive roots sent outside `R.posRoots γ` by `w`. -/
noncomputable def separatedPositiveRoots (R : FiniteReflectionSystem E) (γ : E)
    (w : E ≃ₗᵢ[ℝ] E) : Finset E :=
  let _ := Classical.propDecidable; (R.posRoots γ).filter fun α ↦ w α ∉ R.posRoots γ
/-- Membership criterion for `separatedPositiveRoots`. -/
@[simp] theorem mem_separatedPositiveRoots {R : FiniteReflectionSystem E} {γ : E}
    {w : E ≃ₗᵢ[ℝ] E} {α : E} :
    α ∈ R.separatedPositiveRoots γ w ↔ α ∈ R.posRoots γ ∧ w α ∉ R.posRoots γ := by
  let _ := Classical.propDecidable; exact Finset.mem_filter
/-- `separatedPositiveRoots` is a subset of `posRoots`. -/
theorem separatedPositiveRoots_subset (R : FiniteReflectionSystem E) (γ : E)
    (w : E ≃ₗᵢ[ℝ] E) : R.separatedPositiveRoots γ w ⊆ R.posRoots γ :=
  fun _ h ↦ (mem_separatedPositiveRoots.mp h).1
/-- The identity element separates no positive roots. -/
@[simp] theorem separatedPositiveRoots_one (R : FiniteReflectionSystem E) (γ : E) :
    R.separatedPositiveRoots γ 1 = ∅ := by ext α; simp
private theorem separatedPositiveRoots_mul_erase_eq {R : FiniteReflectionSystem E}
    {γ : E} (hγ : R.IsRegular γ) {α : E} (hα : α ∈ R.simpleRoots γ) (w : E ≃ₗᵢ[ℝ] E)
    [DecidableEq E] : (R.separatedPositiveRoots γ (w * rootReflection α)).erase α =
      ((R.separatedPositiveRoots γ w).erase α).image (rootReflection α) := by
  ext β; rw [Finset.mem_erase, mem_separatedPositiveRoots, Finset.mem_image]; constructor
  · rintro ⟨hβα, hβpos, hnot⟩
    have hr := Finset.mem_erase.mp
      ((R.rootReflection_mapsTo_erase_posRoots hγ hα) (Finset.mem_erase.mpr ⟨hβα, hβpos⟩))
    exact ⟨rootReflection α β, Finset.mem_erase.mpr
      ⟨hr.1, mem_separatedPositiveRoots.mpr ⟨hr.2, hnot⟩⟩, rootReflection_apply_self α β⟩
  · rintro ⟨δ, hδ, rfl⟩; rw [Finset.mem_erase, mem_separatedPositiveRoots] at hδ
    have hr := Finset.mem_erase.mp
      ((R.rootReflection_mapsTo_erase_posRoots hγ hα) (Finset.mem_erase.mpr ⟨hδ.1, hδ.2.1⟩))
    refine ⟨hr.1, hr.2, ?_⟩; change w (rootReflection α (rootReflection α δ)) ∉ R.posRoots γ
    rw [rootReflection_apply_self]; exact hδ.2.2
/-- Appending a simple reflection `s_α` with `w α ∈ Φ⁺` increases separated roots by `1`. -/
theorem card_separatedPositiveRoots_mul_of_mem {R : FiniteReflectionSystem E}
    {γ : E} (hγ : R.IsRegular γ) (w : E ≃ₗᵢ[ℝ] E)
    {α : E} (hα : α ∈ R.simpleRoots γ) (hwα : w α ∈ R.posRoots γ) :
    (R.separatedPositiveRoots γ (w * rootReflection α)).card =
    (R.separatedPositiveRoots γ w).card + 1 := by
  let _ := Classical.decEq E
  have hnot : α ∉ R.separatedPositiveRoots γ w := fun h ↦ (mem_separatedPositiveRoots.mp h).2 hwα
  have hsep : α ∈ R.separatedPositiveRoots γ (w * rootReflection α) := by
    refine mem_separatedPositiveRoots.mpr ⟨R.simpleRoots_subset_posRoots γ hα, ?_⟩
    change w (rootReflection α α) ∉ R.posRoots γ; rw [rootReflection_self, map_neg]; intro hneg
    have h1 := (mem_posRoots.mp hwα).2; have h2 := (mem_posRoots.mp hneg).2
    rw [inner_neg_left] at h2; linarith
  rw [← Finset.card_erase_add_one hsep, R.separatedPositiveRoots_mul_erase_eq hγ hα w,
    Finset.card_image_of_injective _ (rootReflection α).injective, Finset.erase_eq_of_notMem hnot]
/-- Appending a simple reflection `s_α` with `w α ∉ Φ⁺` decreases separated roots by `1`. -/
theorem card_separatedPositiveRoots_mul_of_notMem {R : FiniteReflectionSystem E}
    {γ : E} (hγ : R.IsRegular γ) {w : E ≃ₗᵢ[ℝ] E} (hw : w ∈ R.reflectionGroup)
    {α : E} (hα : α ∈ R.simpleRoots γ) (hwα : w α ∉ R.posRoots γ) :
    (R.separatedPositiveRoots γ (w * rootReflection α)).card + 1 =
    (R.separatedPositiveRoots γ w).card := by
  let _ := Classical.decEq E; have hα_pos := R.simpleRoots_subset_posRoots γ hα
  have hsep : α ∈ R.separatedPositiveRoots γ w := mem_separatedPositiveRoots.mpr ⟨hα_pos, hwα⟩
  have hnot : α ∉ R.separatedPositiveRoots γ (w * rootReflection α) := fun h ↦ by
    have h' : w (rootReflection α α) ∉ R.posRoots γ := (mem_separatedPositiveRoots.mp h).2
    rw [rootReflection_self, map_neg] at h'; exact h' ((R.neg_mem_posRoots_iff hγ
      (R.mem_roots_of_mem_reflectionGroup hw (R.posRoots_subset γ hα_pos))).mpr hwα)
  rw [← Finset.erase_eq_of_notMem hnot, R.separatedPositiveRoots_mul_erase_eq hγ hα w,
    Finset.card_image_of_injective _ (rootReflection α).injective, Finset.card_erase_add_one hsep]
private theorem list_simpleRoots_prod_mem {R : FiniteReflectionSystem E} {γ : E}
    (L : List E) (hL : ∀ α ∈ L, α ∈ R.simpleRoots γ) :
    (L.map rootReflection).prod ∈ R.reflectionGroup := by
  induction L with | nil => simp | cons α L ih =>
    rw [List.map_cons, List.prod_cons]; exact R.reflectionGroup.mul_mem
      (R.rootReflection_mem_reflectionGroup <| R.simpleRoots_subset_roots γ <|
        hL α List.mem_cons_self) (ih fun β hβ ↦ hL β (List.mem_cons_of_mem α hβ))
private theorem card_separatedPositiveRoots_listProd_le {R : FiniteReflectionSystem E}
    {γ : E} (hγ : R.IsRegular γ) (L : List E) (hL : ∀ α ∈ L, α ∈ R.simpleRoots γ) :
    (R.separatedPositiveRoots γ (L.map rootReflection).prod).card ≤ L.length := by
  induction L using List.reverseRecOn with | nil => simp | append_singleton M α ih =>
    have hM : ∀ β ∈ M, β ∈ R.simpleRoots γ := fun β hβ ↦ hL β (List.mem_append_left _ hβ)
    have hα : α ∈ R.simpleRoots γ := hL α (List.mem_append_right _ List.mem_cons_self)
    rw [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
      List.length_append, List.length_singleton]
    have hstep : (R.separatedPositiveRoots γ ((M.map rootReflection).prod * rootReflection α)).card
        ≤ (R.separatedPositiveRoots γ (M.map rootReflection).prod).card + 1 := by
      by_cases h : (M.map rootReflection).prod α ∈ R.posRoots γ
      · exact (R.card_separatedPositiveRoots_mul_of_mem hγ _ hα h).le
      · have := R.card_separatedPositiveRoots_mul_of_notMem hγ
          (R.list_simpleRoots_prod_mem M hM) hα h; omega
    exact hstep.trans (Nat.add_le_add_right (ih hM) 1)
/-- Minimal simple-reflection word length of `w` with respect to `γ`. -/
noncomputable def reflectionLength (R : FiniteReflectionSystem E) (γ : E)
    (w : E ≃ₗᵢ[ℝ] E) : ℕ :=
  sInf {n : ℕ | ∃ L : List E, L.length = n ∧ (∀ α ∈ L, α ∈ R.simpleRoots γ) ∧
    (L.map rootReflection).prod = w}
/-- Defining equation of `reflectionLength`. -/
theorem reflectionLength_def (R : FiniteReflectionSystem E) (γ : E) (w : E ≃ₗᵢ[ℝ] E) :
    R.reflectionLength γ w = sInf {n : ℕ | ∃ L : List E, L.length = n ∧
      (∀ α ∈ L, α ∈ R.simpleRoots γ) ∧ (L.map rootReflection).prod = w} := by rfl
private theorem prod_reverse_rootReflection (L : List E) :
    (L.reverse.map rootReflection).prod = (L.map rootReflection).prod⁻¹ := by
  induction L with | nil => simp | cons α L ih =>
    rw [List.reverse_cons, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, ih, List.map_cons, List.prod_cons, mul_inv_rev, rootReflection_inv]
/-- Every element of `R.reflectionGroup` is a product of simple reflections. -/
theorem exists_list_simpleRoots_prod_eq {R : FiniteReflectionSystem E} {γ : E}
    (hγ : R.IsRegular γ) {w : E ≃ₗᵢ[ℝ] E} (hw : w ∈ R.reflectionGroup) :
    ∃ L : List E, (∀ α ∈ L, α ∈ R.simpleRoots γ) ∧ (L.map rootReflection).prod = w := by
  rw [← R.simpleRoots_generate_reflectionGroup hγ] at hw
  induction hw using Subgroup.closure_induction with
  | mem _ h =>
    rcases h with ⟨α, hα, rfl⟩; exact ⟨[α], fun _ h ↦ (List.mem_singleton.mp h) ▸ hα, by simp⟩
  | one => exact ⟨[], fun _ h ↦ (List.not_mem_nil h).elim, by simp⟩
  | mul _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨L₁, hL₁, rfl⟩; rcases ih₂ with ⟨L₂, hL₂, rfl⟩
    exact ⟨L₁ ++ L₂, fun β hβ ↦ (List.mem_append.mp hβ).elim (hL₁ β) (hL₂ β), by simp⟩
  | inv _ _ ih => rcases ih with ⟨L, hL, rfl⟩; exact ⟨L.reverse,
      fun β hβ ↦ hL β (List.mem_reverse.mp hβ), prod_reverse_rootReflection L⟩
/-- Existence of a reduced word realizing `reflectionLength`. -/
theorem exists_list_simpleRoots_length_eq {R : FiniteReflectionSystem E} {γ : E}
    (hγ : R.IsRegular γ) {w : E ≃ₗᵢ[ℝ] E} (hw : w ∈ R.reflectionGroup) :
    ∃ L : List E, L.length = R.reflectionLength γ w ∧
      (∀ α ∈ L, α ∈ R.simpleRoots γ) ∧ (L.map rootReflection).prod = w := by
  obtain ⟨L, hL, hprod⟩ := R.exists_list_simpleRoots_prod_eq hγ hw; rw [reflectionLength_def]
  exact Nat.sInf_mem (s := {n : ℕ | ∃ L : List E, L.length = n ∧
    (∀ α ∈ L, α ∈ R.simpleRoots γ) ∧ (L.map rootReflection).prod = w}) ⟨L.length, L, rfl, hL, hprod⟩
/-- Upper bound on `reflectionLength` from any representing simple-reflection word. -/
theorem reflectionLength_le_of_list {R : FiniteReflectionSystem E} (γ : E) {w : E ≃ₗᵢ[ℝ] E}
    {L : List E} (hL : ∀ α ∈ L, α ∈ R.simpleRoots γ) (hprod : (L.map rootReflection).prod = w) :
    R.reflectionLength γ w ≤ L.length := Nat.sInf_le ⟨L, rfl, hL, hprod⟩
/-- The identity element has length `0`. -/
@[simp] theorem reflectionLength_one (R : FiniteReflectionSystem E) (γ : E) :
    R.reflectionLength γ 1 = 0 := Nat.eq_zero_of_le_zero
  (R.reflectionLength_le_of_list γ (L := []) (fun _ h ↦ (List.not_mem_nil h).elim) (by simp))
/-- Simple reflections have length `1`. -/
theorem reflectionLength_simpleReflection {R : FiniteReflectionSystem E} {γ : E}
    (hγ : R.IsRegular γ) {α : E} (hα : α ∈ R.simpleRoots γ) :
    R.reflectionLength γ (rootReflection α) = 1 := by
  have hle : R.reflectionLength γ (rootReflection α) ≤ 1 := R.reflectionLength_le_of_list γ
    (L := [α]) (fun β hβ ↦ (List.mem_singleton.mp hβ) ▸ hα) (by simp)
  have hne : R.reflectionLength γ (rootReflection α) ≠ 0 := fun h0 ↦ by
    obtain ⟨L, hlen, _, hprod⟩ := R.exists_list_simpleRoots_length_eq hγ
      (R.rootReflection_mem_reflectionGroup (R.simpleRoots_subset_roots γ hα))
    rw [h0, List.length_eq_zero_iff] at hlen; subst hlen
    have hself : α = -α := by
      simpa [rootReflection_self] using congrArg (fun f : E ≃ₗᵢ[ℝ] E ↦ f α) hprod
    have h1 := (mem_posRoots.mp (R.simpleRoots_subset_posRoots γ hα)).2
    have h2 : 0 < ⟪-α, γ⟫ := hself ▸ h1; rw [inner_neg_left] at h2; linarith
  omega
private theorem exists_split_of_listProd_notMem_posRoots {R : FiniteReflectionSystem E}
    {γ : E} (hγ : R.IsRegular γ) (M : List E) (hM : ∀ β ∈ M, β ∈ R.simpleRoots γ)
    {α : E} (hα : α ∈ R.posRoots γ) (hnot : (M.map rootReflection).prod α ∉ R.posRoots γ) :
    ∃ M₁ M₂ : List E, ∃ δ : E, M = M₁ ++ [δ] ++ M₂ ∧ (M₂.map rootReflection).prod α = δ := by
  induction M with
  | nil => exact (hnot (by simpa [LinearIsometryEquiv.coe_one] using hα)).elim
  | cons β N ih =>
    have hβ := hM β List.mem_cons_self
    have hN : ∀ η ∈ N, η ∈ R.simpleRoots γ := fun η hη ↦ hM η (List.mem_cons_of_mem β hη)
    rw [List.map_cons, List.prod_cons] at hnot
    change rootReflection β ((N.map rootReflection).prod α) ∉ R.posRoots γ at hnot
    by_cases hv : (N.map rootReflection).prod α ∈ R.posRoots γ
    · exact ⟨[], N, β, rfl, by_contra fun hne ↦ hnot
        (R.rootReflection_mem_posRoots_of_mem_simpleRoots hγ hβ hv hne)⟩
    · obtain ⟨N₁, N₂, δ, hNeq, hprod⟩ := ih hN hv; exact ⟨β :: N₁, N₂, δ, by simp [hNeq], hprod⟩
/-- Humphreys's Deletion Condition: any simple-reflection word whose separated root count is
strictly smaller than its length can be shortened by deleting two letters without changing its
product. -/
theorem deletion_condition {R : FiniteReflectionSystem E} {γ : E} (hγ : R.IsRegular γ)
    (L : List E) (hL : ∀ α ∈ L, α ∈ R.simpleRoots γ)
    (hlt : (R.separatedPositiveRoots γ (L.map rootReflection).prod).card < L.length) :
    ∃ L' : List E, (∀ α ∈ L', α ∈ R.simpleRoots γ) ∧ L'.length + 2 = L.length ∧
      (L'.map rootReflection).prod = (L.map rootReflection).prod := by
  induction L using List.reverseRecOn with | nil => simp at hlt | append_singleton M α ih =>
    have hM : ∀ β ∈ M, β ∈ R.simpleRoots γ := fun β hβ ↦ hL β (List.mem_append_left _ hβ)
    have hα : α ∈ R.simpleRoots γ := hL α (List.mem_append_right _ List.mem_cons_self)
    set u : E ≃ₗᵢ[ℝ] E := (M.map rootReflection).prod
    have hprod_eq : ((M ++ [α]).map rootReflection).prod = u * rootReflection α := by simp [u]
    rw [hprod_eq, List.length_append, List.length_singleton] at hlt
    by_cases huα : u α ∈ R.posRoots γ
    · rw [R.card_separatedPositiveRoots_mul_of_mem hγ u hα huα] at hlt
      obtain ⟨M', hM', hlenM', hprodM'⟩ := ih hM (Nat.lt_of_add_lt_add_right hlt)
      refine ⟨M' ++ [α], fun β hβ ↦ (List.mem_append.mp hβ).elim (hM' β)
        (fun h ↦ (List.mem_singleton.mp h) ▸ hα), by simp [hlenM'], by simp [u, hprodM']⟩
    · obtain ⟨M₁, M₂, δ, hMeq, hM₂α⟩ := R.exists_split_of_listProd_notMem_posRoots hγ M hM
        (R.simpleRoots_subset_posRoots γ hα) huα
      refine ⟨M₁ ++ M₂, fun β hβ ↦ hM β ?_, ?_, ?_⟩
      · rw [hMeq]; exact (List.mem_append.mp hβ).elim
          (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _)
      · rw [hMeq]; simp only [List.length_append, List.length_singleton]; omega
      · set w₁ := (M₁.map rootReflection).prod; set w₂ := (M₂.map rootReflection).prod
        have hu_split : u = w₁ * rootReflection δ * w₂ := by
          simp only [u, w₁, w₂]; rw [hMeq]; simp [mul_assoc]
        have hconj : rootReflection δ * w₂ = w₂ * rootReflection α := by
          have h := rootReflection_conj w₂ α; rw [hM₂α] at h
          rw [← h, mul_assoc, mul_assoc, inv_mul_cancel, mul_one]
        rw [hprod_eq, hu_split, mul_assoc, mul_assoc, ← hconj, ← mul_assoc (rootReflection δ),
          rootReflection_mul_self, one_mul]; simp [w₁, w₂]
/-- Headline inversion-length identity: the word length of `w ∈ R.reflectionGroup` equals the
number of positive roots mapped to negative roots by `w`. -/
theorem length_eq_separatedPositiveRoots_card (R : FiniteReflectionSystem E) {γ : E}
    (hγ : R.IsRegular γ) {w : E ≃ₗᵢ[ℝ] E} (hw : w ∈ R.reflectionGroup) :
    R.reflectionLength γ w = (R.separatedPositiveRoots γ w).card := by
  obtain ⟨L, hlen, hL, hprod⟩ := R.exists_list_simpleRoots_length_eq hγ hw
  have hle : (R.separatedPositiveRoots γ w).card ≤ R.reflectionLength γ w := by
    rw [← hlen, ← hprod]; exact R.card_separatedPositiveRoots_listProd_le hγ L hL
  refine le_antisymm ?_ hle; by_contra! hlt; rw [← hlen, ← hprod] at hlt
  obtain ⟨L', hL', _, hprod'⟩ := R.deletion_condition hγ L hL hlt
  have hle' := R.reflectionLength_le_of_list γ hL' (hprod'.trans hprod); omega
/-- An element of `R.reflectionGroup` has length `0` if and only if it is `1`. -/
theorem reflectionLength_eq_zero_iff {R : FiniteReflectionSystem E} {γ : E}
    (hγ : R.IsRegular γ) {w : E ≃ₗᵢ[ℝ] E} (hw : w ∈ R.reflectionGroup) :
    R.reflectionLength γ w = 0 ↔ w = 1 := by
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ h1 ▸ R.reflectionLength_one γ⟩
  obtain ⟨L, hlen, _, hprod⟩ := R.exists_list_simpleRoots_length_eq hγ hw
  rw [h0, List.length_eq_zero_iff] at hlen; subst hlen; simpa using hprod.symm
/-- An element of `R.reflectionGroup` stabilizing `R.posRoots γ` is the identity. -/
theorem eq_one_of_posRoots_image_eq {R : FiniteReflectionSystem E} {γ : E}
    (hγ : R.IsRegular γ) {w : E ≃ₗᵢ[ℝ] E} (hw : w ∈ R.reflectionGroup) [DecidableEq E]
    (himg : (R.posRoots γ).image w = R.posRoots γ) : w = 1 := by
  have hsep : R.separatedPositiveRoots γ w = ∅ := by
    ext α; simp only [mem_separatedPositiveRoots, Finset.notMem_empty, iff_false, not_and, not_not]
    exact fun hα ↦ himg ▸ Finset.mem_image_of_mem w hα
  have hlen := R.length_eq_separatedPositiveRoots_card hγ hw
  rw [hsep, Finset.card_empty] at hlen; exact (R.reflectionLength_eq_zero_iff hγ hw).mp hlen
/-- Simple transitivity of `R.reflectionGroup` on positive root systems. -/
theorem existsUnique_reflectionGroup_posRoots_eq (R : FiniteReflectionSystem E)
    {γ₁ γ₂ : E} (hγ₁ : R.IsRegular γ₁) (hγ₂ : R.IsRegular γ₂) [DecidableEq E] :
    ∃! w : R.reflectionGroup, (R.posRoots γ₁).image w.1 = R.posRoots γ₂ := by
  obtain ⟨w, hw, himg⟩ := R.exists_simpleReflectionGroup_posRoots_eq hγ₂ hγ₁
  have hw_full := R.simpleReflectionGroup_le_reflectionGroup γ₂ hw
  refine ⟨⟨w, hw_full⟩, himg, fun ⟨w', hw'⟩ himg' ↦ ?_⟩; ext1
  have himg_id : (R.posRoots γ₁).image (⇑(w⁻¹ * w')) = R.posRoots γ₁ := by
    change (R.posRoots γ₁).image (⇑w.symm ∘ ⇑w') = R.posRoots γ₁
    rw [← Finset.image_image, himg', ← himg, Finset.image_image]
    simp only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply, Finset.image_id']
  exact (inv_mul_eq_one.mp (R.eq_one_of_posRoots_image_eq hγ₁
    (R.reflectionGroup.mul_mem (R.reflectionGroup.inv_mem hw_full) hw') himg_id)).symm
/-- Simple transitivity of `R.reflectionGroup` on open Weyl chambers. -/
theorem existsUnique_reflectionGroup_weylChamber_eq (R : FiniteReflectionSystem E)
    {γ₁ γ₂ : E} (hγ₁ : R.IsRegular γ₁) (hγ₂ : R.IsRegular γ₂) :
    ∃! w : R.reflectionGroup, w.1 '' R.weylChamber γ₁ = R.weylChamber γ₂ := by
  let _ := Classical.decEq E
  obtain ⟨⟨w, hw⟩, himg, huniq⟩ := R.existsUnique_reflectionGroup_posRoots_eq hγ₁ hγ₂
  refine ⟨⟨w, hw⟩, ?_, fun ⟨w', hw'⟩ hch ↦ huniq ⟨w', hw'⟩ ?_⟩
  · dsimp only; rw [R.weylChamber_image_of_mem_reflectionGroup hw γ₁]
    exact R.weylChamber_eq_of_posRoots_eq ((R.posRoots_map_of_mem_reflectionGroup hw γ₁).trans himg)
  · dsimp only at hch ⊢; rw [R.weylChamber_image_of_mem_reflectionGroup hw' γ₁] at hch
    rw [← R.posRoots_map_of_mem_reflectionGroup hw' γ₁]
    exact (R.posRoots_eq_of_mem_weylChamber (R.isRegular_map_of_mem_reflectionGroup hw' hγ₁)
      (hch ▸ R.mem_weylChamber_self γ₂)).symm
private theorem image_posRoots_eq_neg_iff {R : FiniteReflectionSystem E} {γ : E}
    (hγ : R.IsRegular γ) {w : E ≃ₗᵢ[ℝ] E} (hw : w ∈ R.reflectionGroup) [DecidableEq E] :
    (R.posRoots γ).image w = (R.posRoots γ).image (-·) ↔
      ∀ α ∈ R.posRoots γ, w α ∉ R.posRoots γ := by
  refine ⟨fun h α hα hpos ↦ ?_, fun hnot ↦ Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_)
      (by simp only [Finset.card_image_of_injective _ neg_injective,
        Finset.card_image_of_injective _ w.injective, le_rfl])⟩
  · rcases Finset.mem_image.mp (h ▸ Finset.mem_image_of_mem w hα) with ⟨β, hβ, hβeq⟩
    have h1 := (mem_posRoots.mp hpos).2; have h2 := (mem_posRoots.mp hβ).2
    rw [← hβeq, inner_neg_left] at h1; linarith
  · rcases Finset.mem_image.mp hx with ⟨α, hα, rfl⟩
    exact Finset.mem_image.mpr ⟨-w α, (R.neg_mem_posRoots_iff hγ
      (R.mem_roots_of_mem_reflectionGroup hw (R.posRoots_subset γ hα))).mpr (hnot α hα), neg_neg _⟩
/-- Existence and uniqueness of the longest element `w₀` sending all positive roots to negative
roots. -/
theorem existsUnique_longestElement (R : FiniteReflectionSystem E) {γ : E} (hγ : R.IsRegular γ) :
    ∃! w₀ : R.reflectionGroup, ∀ α ∈ R.posRoots γ, w₀.1 α ∉ R.posRoots γ := by
  let _ := Classical.decEq E
  obtain ⟨⟨w₀, hw₀⟩, himg, huniq⟩ :=
    R.existsUnique_reflectionGroup_posRoots_eq hγ (R.isRegular_neg hγ)
  rw [R.posRoots_neg_eq γ] at himg huniq
  exact ⟨⟨w₀, hw₀⟩, (R.image_posRoots_eq_neg_iff hγ hw₀).mp himg,
    fun w hw ↦ huniq w ((R.image_posRoots_eq_neg_iff hγ w.2).mpr hw)⟩
/-- The unique longest element `w₀` of `R.reflectionGroup` relative to `γ`. -/
noncomputable def longestElement (R : FiniteReflectionSystem E) {γ : E}
    (hγ : R.IsRegular γ) : R.reflectionGroup := Classical.choose (R.existsUnique_longestElement hγ)
/-- Defining equation of `longestElement`. -/
theorem longestElement_def (R : FiniteReflectionSystem E) {γ : E} (hγ : R.IsRegular γ) :
    R.longestElement hγ = Classical.choose (R.existsUnique_longestElement hγ) := by rfl
/-- The longest element maps every positive root outside `R.posRoots γ`. -/
theorem longestElement_spec (R : FiniteReflectionSystem E) {γ : E} (hγ : R.IsRegular γ) :
    ∀ α ∈ R.posRoots γ, (R.longestElement hγ).1 α ∉ R.posRoots γ :=
  (Classical.choose_spec (R.existsUnique_longestElement hγ)).1
/-- The longest element maps `R.posRoots γ` onto `-(R.posRoots γ)`. -/
theorem posRoots_image_longestElement (R : FiniteReflectionSystem E) {γ : E}
    (hγ : R.IsRegular γ) [DecidableEq E] :
    (R.posRoots γ).image (R.longestElement hγ).1 = (R.posRoots γ).image (-·) :=
  (R.image_posRoots_eq_neg_iff hγ (R.longestElement hγ).2).mpr (R.longestElement_spec hγ)
/-- The longest element is an involution: `w₀ * w₀ = 1`. -/
@[simp] theorem longestElement_sq (R : FiniteReflectionSystem E) {γ : E} (hγ : R.IsRegular γ) :
    R.longestElement hγ * R.longestElement hγ = 1 := by
  let _ := Classical.decEq E; ext1
  refine R.eq_one_of_posRoots_image_eq hγ (R.longestElement hγ * R.longestElement hγ).2 ?_
  rw [show (⇑(R.longestElement hγ * R.longestElement hγ).1 : E → E) =
      (R.longestElement hγ).1 ∘ (R.longestElement hγ).1 from rfl,
    ← Finset.image_image, R.posRoots_image_longestElement hγ, Finset.image_image,
    show (⇑(R.longestElement hγ).1 ∘ fun x : E ↦ -x) = (fun x : E ↦ -x) ∘ (R.longestElement hγ).1
      from funext fun x ↦ map_neg _ x,
    ← Finset.image_image, R.posRoots_image_longestElement hγ, Finset.image_image]
  simp only [Function.comp_def, neg_neg, Finset.image_id']
/-- The longest element separates every positive root. -/
@[simp] theorem separatedPositiveRoots_longestElement (R : FiniteReflectionSystem E) {γ : E}
    (hγ : R.IsRegular γ) : R.separatedPositiveRoots γ (R.longestElement hγ).1 = R.posRoots γ := by
  ext α; simp only [mem_separatedPositiveRoots, and_iff_left_iff_imp]
  exact R.longestElement_spec hγ α
/-- The word length of `w₀` equals `(R.posRoots γ).card`. -/
theorem reflectionLength_longestElement (R : FiniteReflectionSystem E) {γ : E}
    (hγ : R.IsRegular γ) : R.reflectionLength γ (R.longestElement hγ).1 = (R.posRoots γ).card := by
  rw [R.length_eq_separatedPositiveRoots_card hγ (R.longestElement hγ).2,
    R.separatedPositiveRoots_longestElement hγ]
/-- Every element of `R.reflectionGroup` has word length at most `w₀`'s length. -/
theorem reflectionLength_le_longestElement (R : FiniteReflectionSystem E) {γ : E}
    (hγ : R.IsRegular γ) {w : E ≃ₗᵢ[ℝ] E} (hw : w ∈ R.reflectionGroup) :
    R.reflectionLength γ w ≤ R.reflectionLength γ (R.longestElement hγ).1 := by
  rw [R.length_eq_separatedPositiveRoots_card hγ hw, R.reflectionLength_longestElement hγ]
  exact Finset.card_le_card (R.separatedPositiveRoots_subset γ w)
/-- `w₀` is the unique element of `R.reflectionGroup` achieving the maximum word length. -/
theorem reflectionLength_eq_longestElement_iff (R : FiniteReflectionSystem E) {γ : E}
    (hγ : R.IsRegular γ) {w : E ≃ₗᵢ[ℝ] E} (hw : w ∈ R.reflectionGroup) :
    R.reflectionLength γ w = R.reflectionLength γ (R.longestElement hγ).1 ↔
    w = (R.longestElement hγ).1 := by
  refine ⟨fun hlen ↦ ?_, fun h ↦ h ▸ rfl⟩
  rw [R.length_eq_separatedPositiveRoots_card hγ hw, R.reflectionLength_longestElement hγ] at hlen
  have hsep : R.separatedPositiveRoots γ w = R.posRoots γ :=
    Finset.eq_of_subset_of_card_le (R.separatedPositiveRoots_subset γ w) hlen.ge
  exact congrArg Subtype.val ((Classical.choose_spec (R.existsUnique_longestElement hγ)).2 ⟨w, hw⟩
    (fun α hα ↦ (mem_separatedPositiveRoots.mp (hsep ▸ hα)).2))
/-- Multiplying by `w₀` complements word length: `ℓ(w₀ w) = |Φ⁺| - ℓ(w)`. -/
theorem reflectionLength_longestElement_mul (R : FiniteReflectionSystem E) {γ : E}
    (hγ : R.IsRegular γ) {w : E ≃ₗᵢ[ℝ] E} (hw : w ∈ R.reflectionGroup) :
    R.reflectionLength γ ((R.longestElement hγ).1 * w) =
    (R.posRoots γ).card - R.reflectionLength γ w := by
  classical
  have hprod_mem := R.reflectionGroup.mul_mem (R.longestElement hγ).2 hw
  rw [R.length_eq_separatedPositiveRoots_card hγ hprod_mem,
    R.length_eq_separatedPositiveRoots_card hγ hw]
  have hsep : R.separatedPositiveRoots γ ((R.longestElement hγ).1 * w) =
      R.posRoots γ \ R.separatedPositiveRoots γ w := by
    ext α; simp only [mem_separatedPositiveRoots, Finset.mem_sdiff, not_and, not_not]
    refine ⟨fun ⟨hα, hnot⟩ ↦ ⟨hα, fun _ ↦ ?_⟩,
      fun ⟨hα, himp⟩ ↦ ⟨hα, R.longestElement_spec hγ (w α) (himp hα)⟩⟩
    by_contra hwα; have hneg := (R.neg_mem_posRoots_iff hγ
      (R.mem_roots_of_mem_reflectionGroup hw (R.posRoots_subset γ hα))).mpr hwα
    have hnot2 := R.longestElement_spec hγ (-w α) hneg; rw [map_neg] at hnot2
    exact hnot2 ((R.neg_mem_posRoots_iff hγ
      (R.mem_roots_of_mem_reflectionGroup hprod_mem (R.posRoots_subset γ hα))).mpr hnot)
  rw [hsep, Finset.card_sdiff_of_subset (R.separatedPositiveRoots_subset γ w)]
end FiniteReflectionSystem
/-- Humphreys's generation theorem: simple reflections generate `R.reflectionGroup`. -/
theorem simpleRoots_generate_reflectionGroup (R : FiniteReflectionSystem E) {γ : E}
    (hγ : R.IsRegular γ) : R.simpleReflectionGroup γ = R.reflectionGroup :=
  FiniteReflectionSystem.simpleRoots_generate_reflectionGroup R hγ
/-- Headline inversion-length identity: the word length of `w ∈ R.reflectionGroup` equals the
number of positive roots mapped to negative roots by `w`. -/
theorem length_eq_separatedPositiveRoots_card (R : FiniteReflectionSystem E) {γ : E}
    (hγ : R.IsRegular γ) {w : E ≃ₗᵢ[ℝ] E} (hw : w ∈ R.reflectionGroup) :
    R.reflectionLength γ w = (R.separatedPositiveRoots γ w).card :=
  FiniteReflectionSystem.length_eq_separatedPositiveRoots_card R hγ hw
end SystemDef
section Witnesses
private noncomputable def dihedralVec (m : ℕ) (k : ℤ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos (k * Real.pi / m), Real.sin (k * Real.pi / m)]
private theorem dihedralVec_norm_sq (m : ℕ) (k : ℤ) : ‖dihedralVec m k‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [dihedralVec, Real.cos_sq_add_sin_sq]
private theorem dihedralVec_inner (m : ℕ) (j k : ℤ) :
    ⟪dihedralVec m j, dihedralVec m k⟫ = Real.cos ((j - k : ℤ) * Real.pi / m) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [dihedralVec, Fin.isValue, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [mul_comm (Real.cos _), mul_comm (Real.sin _), ← Real.cos_sub]; congr 1; push_cast; ring
private theorem rootReflection_dihedralVec {m : ℕ} (hm : m ≠ 0) (j k : ℤ) :
    rootReflection (dihedralVec m j) (dihedralVec m k) = dihedralVec m (2 * j - k + m) := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rw [rootReflection_apply, dihedralVec_norm_sq m j, dihedralVec_inner, div_one]
  set a : ℝ := (j : ℝ) * Real.pi / m; set b : ℝ := ((j : ℝ) - k) * Real.pi / m
  have hk : (k : ℝ) * Real.pi / m = a - b := by dsimp [a, b]; ring
  have hm' : ((2 * j - k + m : ℤ) : ℝ) * Real.pi / m = a + b + Real.pi := by
    dsimp [a, b]; push_cast; field_simp [hmR]; ring
  ext i; fin_cases i <;> simp only [dihedralVec, Int.cast_sub, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  · rw [hk, hm', Real.cos_add_pi, Real.cos_add, Real.cos_sub]; ring
  · rw [hk, hm', Real.sin_add_pi, Real.sin_add, Real.sin_sub]; ring
private theorem dihedralVec_mod {m : ℕ} (hm : m ≠ 0) (n : ℤ) :
    ∃ k : Fin (2 * m), dihedralVec m n = dihedralVec m k.1 := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm; have h2m : (0 : ℤ) < 2 * m := by omega
  let r : ℤ := n % (2 * m : ℤ); have hr0 : 0 ≤ r := Int.emod_nonneg n h2m.ne'
  have hrlt : r < 2 * m := Int.emod_lt_of_pos n h2m; refine ⟨⟨r.toNat, by omega⟩, ?_⟩
  rw [Int.toNat_of_nonneg hr0]
  have hdiv : (n : ℝ) * Real.pi / m =
      (r : ℝ) * Real.pi / m + ((n / (2 * m : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
    have hmod : (n : ℝ) = (r : ℝ) + 2 * m * ((n / (2 * m : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast (Int.emod_add_mul_ediv n (2 * m)).symm
    rw [hmod]; field_simp [hmR]
  ext i; fin_cases i <;>
    simp [dihedralVec, hdiv, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
/-- The dihedral reflection system `I_2(m)` in `ℝ²` (`m ≥ 2`), with `2m` unit roots. -/
noncomputable def dihedralSystem (m : ℕ) (hm : 2 ≤ m) :
    FiniteReflectionSystem (EuclideanSpace ℝ (Fin 2)) :=
  FiniteReflectionSystem.mk (Finset.univ.image fun k : Fin (2 * m) ↦ dihedralVec m k.1)
    ⟨fun h0 ↦ by
      rcases Finset.mem_image.mp h0 with ⟨k, _, hk⟩; have h := dihedralVec_norm_sq m k.1
      rw [hk, norm_zero, zero_pow two_ne_zero] at h; norm_num at h, fun α hα β hβ ↦ by
      rcases Finset.mem_image.mp hα with ⟨j, _, rfl⟩; rcases Finset.mem_image.mp hβ with ⟨k, _, rfl⟩
      rw [rootReflection_dihedralVec (by omega : m ≠ 0)]
      obtain ⟨r, hr⟩ := dihedralVec_mod (by omega : m ≠ 0) (2 * j.1 - k.1 + m)
      exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr.symm⟩, fun α hα c hc ↦ by
      rcases Finset.mem_image.mp hα with ⟨j, _, rfl⟩; rcases Finset.mem_image.mp hc with ⟨k, _, hk⟩
      have h1 := dihedralVec_norm_sq m j.1; have h2 := dihedralVec_norm_sq m k.1
      rw [hk, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, h1, mul_one] at h2
      exact sq_eq_one_iff.mp h2⟩
/-- Membership criterion for `dihedralSystem m hm`. -/
@[simp] theorem mem_dihedralSystem_roots (m : ℕ) (hm : 2 ≤ m) {α : EuclideanSpace ℝ (Fin 2)} :
    α ∈ (dihedralSystem m hm).roots ↔
      ∃ k : Fin (2 * m), !₂[Real.cos (k.1 * Real.pi / m), Real.sin (k.1 * Real.pi / m)] = α := by
  change α ∈ Finset.univ.image (fun k : Fin (2 * m) ↦ dihedralVec m k.1) ↔ _; simp [dihedralVec]
/-- The dihedral system `I_2(m)` has exactly `2m` roots. -/
theorem dihedralSystem_card (m : ℕ) (hm : 2 ≤ m) : (dihedralSystem m hm).roots.card = 2 * m := by
  have hinj : Function.Injective (fun k : Fin (2 * m) ↦ dihedralVec m k.1) := by
    suffices hle : ∀ x y : Fin (2 * m), x.1 ≤ y.1 →
        dihedralVec m x.1 = dihedralVec m y.1 → x = y from
      fun a b hab ↦ (le_total a.1 b.1).elim (hle a b · hab) (fun h ↦ (hle b a h hab.symm).symm)
    intro x y hxy hvec; set θ : ℝ := ((y.1 - x.1 : ℕ) : ℝ) * Real.pi / m
    have hcos : Real.cos θ = 1 := by
      have h2 := dihedralVec_inner m y.1 x.1
      rw [hvec, real_inner_self_eq_norm_sq, dihedralVec_norm_sq m y.1] at h2
      rw [show (((y.1 : ℤ) - (x.1 : ℤ) : ℤ) : ℝ) = ((y.1 - x.1 : ℕ) : ℝ) by
        exact_mod_cast (Int.ofNat_sub hxy).symm] at h2; exact h2.symm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hlt : ((y.1 - x.1 : ℕ) : ℝ) < 2 * m := by exact_mod_cast (by omega : y.1 - x.1 < 2 * m)
    have hθ0 : θ = 0 := (Real.cos_eq_one_iff_of_lt_of_lt
      (by linarith [(by positivity : 0 ≤ θ), Real.pi_pos])
      (by rw [div_lt_iff₀ hm_pos]; nlinarith [Real.pi_pos, hlt])).mp hcos
    exact Fin.ext <| by
      have hnat : y.1 - x.1 = 0 := Nat.cast_eq_zero.mp ((mul_eq_zero.mp
        ((div_eq_zero_iff.mp hθ0).resolve_right hm_pos.ne')).resolve_right Real.pi_ne_zero); omega
  change (Finset.univ.image fun k : Fin (2 * m) ↦ dihedralVec m k.1).card = 2 * m
  rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
/-- Explicit non-crystallographic dihedral witness `I_2(5)`: `10` roots, `5` positive roots,
and longest element of length `5`. -/
theorem dihedralSystem_five_witness :
    let R := dihedralSystem 5 (by decide); let γ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    ∃ hγ : R.IsRegular γ, R.roots.card = 10 ∧ (R.posRoots γ).card = 5 ∧
      R.reflectionLength γ (R.longestElement hγ).1 = 5 := by
  intro R γ; have hγ : R.IsRegular γ := fun α hα ↦ by
    change α ∈ Finset.univ.image (fun k : Fin 10 ↦ dihedralVec 5 k.1) at hα
    rcases Finset.mem_image.mp hα with ⟨k, _, rfl⟩
    have hi : ⟪dihedralVec 5 k.1, γ⟫ = Real.cos (k.1 * Real.pi / 5) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [dihedralVec, γ]
    rw [hi, ← Real.sin_pi_div_two_sub]; intro hcos0; obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hcos0
    have hmul : (n : ℝ) * 10 = 5 - 2 * (k.1 : ℝ) :=
      mul_right_cancel₀ Real.pi_ne_zero (by linear_combination 10 * hn)
    have hint : (10 * n + 2 * (k.1 : ℤ) : ℤ) = 5 :=
      Int.cast_injective (α := ℝ) (by push_cast; linarith); omega
  have hpos : (R.posRoots γ).card = 5 := by
    have h2 := R.two_mul_card_posRoots hγ; rw [dihedralSystem_card 5 (by decide)] at h2; omega
  exact ⟨hγ, dihedralSystem_card 5 (by decide), hpos,
    (R.reflectionLength_longestElement hγ).trans hpos⟩
private noncomputable def typeAVec (n : ℕ) (i j : Fin (n + 1)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)
private theorem typeAVec_apply (n : ℕ) (i j k : Fin (n + 1)) :
    typeAVec n i j k = (if k = i then (1 : ℝ) else 0) - (if k = j then 1 else 0) := by
  simp [typeAVec, PiLp.single_apply]
private theorem typeAVec_inner (n : ℕ) (i j : Fin (n + 1))
    (x : EuclideanSpace ℝ (Fin (n + 1))) : ⟪typeAVec n i j, x⟫ = x i - x j := by
  rw [typeAVec, inner_sub_left, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
  simp
private theorem rootReflection_typeAVec_single {n : ℕ} {i j : Fin (n + 1)} (hij : i ≠ j)
    (a : Fin (n + 1)) : rootReflection (typeAVec n i j) (EuclideanSpace.single a (1 : ℝ)) =
      EuclideanSpace.single (Equiv.swap i j a) (1 : ℝ) := by
  have hns : ‖typeAVec n i j‖ ^ 2 = 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩), Finset.sum_eq_zero (fun k hk ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hk; simp [typeAVec_apply, hk.1, hk.2.1]),
      add_zero]; simp [typeAVec_apply, hij, hij.symm]; norm_num
  rw [rootReflection_apply, hns, typeAVec_inner]; by_cases hai : a = i
  · subst hai; simp [hij.symm, Equiv.swap_apply_left, typeAVec]
  · by_cases haj : a = j; · subst haj; simp [hij, Equiv.swap_apply_right, typeAVec]
    · simp [Ne.symm hai, Ne.symm haj, Equiv.swap_apply_of_ne_of_ne hai haj]
/-- The type `A_n` root system in `ℝ^{n+1}`, consisting of `e_i - e_j` (`i ≠ j`). -/
noncomputable def typeASystem (n : ℕ) : FiniteReflectionSystem (EuclideanSpace ℝ (Fin (n + 1))) :=
  FiniteReflectionSystem.mk (Finset.univ.offDiag.image fun p ↦ typeAVec n p.1 p.2) ⟨fun h0 ↦ by
    rcases Finset.mem_image.mp h0 with ⟨⟨i, j⟩, hij, h0⟩; rw [Finset.mem_offDiag] at hij
    have hi := congrArg (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x i) h0
    simp [typeAVec_apply, hij.2.2] at hi, fun α hα β hβ ↦ by
      rcases Finset.mem_image.mp hα with ⟨⟨i, j⟩, hij, rfl⟩
      rcases Finset.mem_image.mp hβ with ⟨⟨a, b⟩, hab, rfl⟩; rw [Finset.mem_offDiag] at hij hab
      have href : rootReflection (typeAVec n i j) (typeAVec n a b) =
          typeAVec n (Equiv.swap i j a) (Equiv.swap i j b) := by
        nth_rw 2 [typeAVec]; rw [map_sub, rootReflection_typeAVec_single hij.2.2 a,
          rootReflection_typeAVec_single hij.2.2 b]; rfl
      rw [href]; exact Finset.mem_image.mpr ⟨(Equiv.swap i j a, Equiv.swap i j b),
        Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
          (Equiv.swap i j).injective.ne hab.2.2⟩, rfl⟩, fun α hα c hc ↦ by
      rcases Finset.mem_image.mp hα with ⟨⟨i, j⟩, hij, rfl⟩
      rcases Finset.mem_image.mp hc with ⟨⟨a, b⟩, hab, hceq⟩; rw [Finset.mem_offDiag] at hij hab
      have ha := congrArg (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x a) hceq
      simp only [PiLp.smul_apply, smul_eq_mul, typeAVec_apply, ↓reduceIte,
        ite_eq_right_iff.mpr fun h ↦ (hab.2.2 h).elim, sub_zero] at ha
      by_cases hai : a = i; · subst hai; simp [hij.2.2] at ha; exact Or.inl ha.symm
      · by_cases haj : a = j; · subst haj; simp [hij.2.2.symm] at ha; exact Or.inr (by linarith)
        · simp [hai, haj] at ha⟩
/-- Membership criterion for `typeASystem n`. -/
@[simp] theorem mem_typeASystem_roots (n : ℕ) {α : EuclideanSpace ℝ (Fin (n + 1))} :
    α ∈ (typeASystem n).roots ↔ ∃ i j : Fin (n + 1), i ≠ j ∧
      EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ) = α := by
  change α ∈ Finset.univ.offDiag.image (fun p ↦ typeAVec n p.1 p.2) ↔ _; simp [typeAVec]
/-- Type `A_n` has `(n + 1) * (n + 1) - (n + 1)` roots. -/
theorem typeASystem_card (n : ℕ) : (typeASystem n).roots.card = (n + 1) * (n + 1) - (n + 1) := by
  have hinj : Set.InjOn (fun p : Fin (n + 1) × Fin (n + 1) ↦ typeAVec n p.1 p.2)
      ↑(Finset.univ.offDiag : Finset (Fin (n + 1) × Fin (n + 1))) := by
    rintro ⟨i, j⟩ hij ⟨a, b⟩ hab heq; rw [Finset.mem_coe, Finset.mem_offDiag] at hij hab
    have hi := congrArg (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x i) heq
    have hj := congrArg (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x j) heq
    simp only [typeAVec_apply, ↓reduceIte, ite_eq_right_iff.mpr fun h ↦ (hij.2.2 h).elim,
      ite_eq_right_iff.mpr fun h ↦ (hij.2.2.symm h).elim, sub_zero, zero_sub] at hi hj
    refine Prod.ext ?_ ?_ <;> by_contra hne
    · by_cases hib : i = b <;> simp [hne, hib] at hi; split_ifs at hi <;> norm_num at hi
    · by_cases hja : j = a <;> simp [hne, hja] at hj; split_ifs at hj <;> norm_num at hj
  exact (Finset.card_image_of_injOn hinj).trans (by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin])
/-- Concrete witness for `A_2`: `6` roots, `3` positive roots, longest element of length `3`. -/
theorem typeASystem_two_witness :
    let R := typeASystem 2; let γ : EuclideanSpace ℝ (Fin 3) := !₂[2, 1, 0]
    ∃ hγ : R.IsRegular γ, R.roots.card = 6 ∧ (R.posRoots γ).card = 3 ∧
      R.reflectionLength γ (R.longestElement hγ).1 = 3 := by
  intro R γ; have hγ : R.IsRegular γ := fun α hα ↦ by
    change α ∈ Finset.univ.offDiag.image (fun p : Fin 3 × Fin 3 ↦ typeAVec 2 p.1 p.2) at hα
    rcases Finset.mem_image.mp hα with ⟨⟨i, j⟩, hij, rfl⟩; rw [Finset.mem_offDiag] at hij
    rw [typeAVec_inner]; fin_cases i <;> fin_cases j <;> simp_all [γ] <;> norm_num
  have hpos : (R.posRoots γ).card = 3 := by
    have h2 := R.two_mul_card_posRoots hγ; rw [typeASystem_card 2] at h2; omega
  exact ⟨hγ, typeASystem_card 2, hpos, (R.reflectionLength_longestElement hγ).trans hpos⟩
private def sgn3 (a : Fin 3) : ℝ := match a with | 0 => -1 | 1 => 0 | 2 => 1
private noncomputable def toTypeBVec {n : ℕ} (f : Fin n → Fin 3) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun k ↦ sgn3 (f k))
private theorem toTypeBVec_inj {n : ℕ} : Function.Injective (@toTypeBVec n) := fun f g h ↦
  funext fun k ↦ by
    have hk : sgn3 (f k) = sgn3 (g k) := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v k) h
    generalize f k = a at hk ⊢; generalize g k = b at hk ⊢
    fin_cases a <;> fin_cases b <;> dsimp [sgn3] at hk <;> first | rfl | norm_num at hk
private def typeBIdx (n : ℕ) : Finset (Fin n → Fin 3) := Finset.univ.filter fun f ↦
  let wt := ∑ k : Fin n, if f k = 1 then (0 : ℕ) else 1; wt = 1 ∨ wt = 2
private theorem mem_typeB_iff {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v ∈ (typeBIdx n).image toTypeBVec ↔
      (∀ k, v k = -1 ∨ v k = 0 ∨ v k = 1) ∧ (‖v‖ ^ 2 = 1 ∨ ‖v‖ ^ 2 = 2) := by
  have hns : ∀ f : Fin n → Fin 3,
      ‖toTypeBVec f‖ ^ 2 = ((∑ k : Fin n, if f k = 1 then (0 : ℕ) else 1 : ℕ) : ℝ) := fun f ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Nat.cast_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (sgn3 (f k)) ^ 2 = _; generalize f k = a; fin_cases a <;> norm_num [sgn3]
  refine ⟨fun hv ↦ ?_, fun ⟨hc, hnorm⟩ ↦ ?_⟩
  · rcases Finset.mem_image.mp hv with ⟨f, hf, rfl⟩
    rw [typeBIdx, Finset.mem_filter] at hf; refine ⟨fun k ↦ ?_, ?_⟩
    · change sgn3 (f k) = -1 ∨ sgn3 (f k) = 0 ∨ sgn3 (f k) = 1
      generalize f k = a; fin_cases a <;> simp [sgn3]
    · rw [hns]; rcases hf.2 with h | h <;> simp [h]
  · let _ := Classical.decEq ℝ
    let f : Fin n → Fin 3 := fun k ↦ if v k = -1 then 0 else if v k = 0 then 1 else 2
    have hfv : toTypeBVec f = v := by
      ext k; change sgn3 (f k) = v k; rcases hc k with h | h | h <;> simp [f, h, sgn3]; norm_num
    refine Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hfv⟩
    have hns' := hns f; rw [hfv] at hns'
    rcases hnorm with h | h <;> [left; right] <;> exact_mod_cast (hns'.symm.trans h)
private theorem typeB_reflection_coord {n : ℕ} {α β : EuclideanSpace ℝ (Fin n)}
    (hαc : ∀ k, α k = -1 ∨ α k = 0 ∨ α k = 1) (hαn : ‖α‖ ^ 2 = 1 ∨ ‖α‖ ^ 2 = 2)
    (hβc : ∀ k, β k = -1 ∨ β k = 0 ∨ β k = 1) (k : Fin n) :
    (rootReflection α β) k = -1 ∨ (rootReflection α β) k = 0 ∨ (rootReflection α β) k = 1 := by
  have hsq1 : ∀ i, α i ≠ 0 → α i ^ 2 = 1 := fun i hi ↦ by
    rcases hαc i with h | h | h <;> simp [h] at hi ⊢
  have hsum : ∑ i : Fin n, α i ^ 2 = ‖α‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq α).symm
  rw [rootReflection_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hk0 : α k = 0; · rw [hk0, mul_zero, sub_zero]; exact hβc k
  · have hksq : α k ^ 2 = 1 := hsq1 k hk0
    have herr : ∑ i ∈ Finset.univ.erase k, α i ^ 2 = ‖α‖ ^ 2 - 1 := by
      linarith [Finset.add_sum_erase Finset.univ (fun i ↦ α i ^ 2) (Finset.mem_univ k), hsum, hksq]
    rcases hαn with h1 | h2
    · have hzero : ∀ i ∈ Finset.univ.erase k, α i = 0 := fun i hi ↦ by
        by_contra hne; linarith [Finset.single_le_sum (f := fun j ↦ α j ^ 2)
          (fun j _ ↦ sq_nonneg _) hi, hsq1 i hne, herr, h1]
      have hinn : ⟪α, β⟫ = α k * β k := by
        rw [PiLp.inner_apply, Finset.sum_eq_single k (fun j _ hjk ↦ by
          simp [hzero j (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩)])
          (fun h ↦ (h (Finset.mem_univ k)).elim)]; simp [mul_comm]
      have hval : β k - 2 * ⟪α, β⟫ / ‖α‖ ^ 2 * α k = -β k := by
        rw [h1, hinn, div_one]; linear_combination -2 * β k * hksq
      rw [hval]; rcases hβc k with h | h | h <;> simp [h]
    · obtain ⟨j, hj, hj0⟩ : ∃ j ∈ Finset.univ.erase k, α j ≠ 0 := by
        by_contra! hall
        linarith [Finset.sum_eq_zero fun i hi ↦ show α i ^ 2 = 0 by rw [hall i hi]; norm_num]
      have herr2 : ∑ i ∈ (Finset.univ.erase k).erase j, α i ^ 2 = 0 := by
        linarith [Finset.add_sum_erase (Finset.univ.erase k) (fun i ↦ α i ^ 2) hj, herr, h2,
          hsq1 j hj0]
      have hzero : ∀ i, i ≠ k → i ≠ j → α i = 0 := fun i hik hij ↦ by
        by_contra hne; linarith [Finset.single_le_sum (f := fun m ↦ α m ^ 2)
          (fun m _ ↦ sq_nonneg _) (Finset.mem_erase.mpr
            ⟨hij, Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩⟩), hsq1 i hne, herr2]
      have hinn : ⟪α, β⟫ = α k * β k + α j * β j := by
        rw [PiLp.inner_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
          ← Finset.add_sum_erase _ _ hj, Finset.sum_eq_zero fun i hi ↦ by
            rw [Finset.mem_erase, Finset.mem_erase] at hi; simp [hzero i hi.2.1 hi.1], add_zero]
        simp [mul_comm]
      have hval : β k - 2 * ⟪α, β⟫ / ‖α‖ ^ 2 * α k = -(α k * α j * β j) := by
        rw [h2, hinn]; linear_combination -β k * hksq
      rw [hval]; rcases hαc k with ha | ha | ha <;> rcases hαc j with hb | hb | hb <;>
        rcases hβc j with hc | hc | hc <;> simp [ha, hb, hc]
/-- The type `B_n` root system in `ℝ^n`, consisting of `±e_i` and `±e_i ± e_j` (`i ≠ j`). -/
noncomputable def typeBSystem (n : ℕ) : FiniteReflectionSystem (EuclideanSpace ℝ (Fin n)) :=
  FiniteReflectionSystem.mk ((typeBIdx n).image toTypeBVec) ⟨fun h0 ↦ by
    rcases ((mem_typeB_iff 0).mp h0).2 with h | h <;> norm_num at h, fun α hα β hβ ↦ by
      obtain ⟨hαc, hαn⟩ := (mem_typeB_iff α).mp hα; obtain ⟨hβc, hβn⟩ := (mem_typeB_iff β).mp hβ
      exact (mem_typeB_iff _).mpr ⟨typeB_reflection_coord hαc hαn hβc, by simpa using hβn⟩,
    fun α hα c hc ↦ by
      obtain ⟨hαc, hαn⟩ := (mem_typeB_iff α).mp hα
      obtain ⟨hcc, hcn⟩ := (mem_typeB_iff (c • α)).mp hc
      have hα_ne : α ≠ 0 := fun h0 ↦ by rcases hαn with h | h <;> rw [h0] at h <;> norm_num at h
      obtain ⟨k, hk⟩ := not_forall.mp fun h ↦ hα_ne (PiLp.ext h)
      have hαk : α k = -1 ∨ α k = 1 := (hαc k).elim Or.inl fun h ↦ Or.inr (h.resolve_left hk)
      have hck := hcc k; simp only [PiLp.smul_apply, smul_eq_mul] at hck
      rcases hck with h | h | h
      · rcases hαk with h' | h' <;> rw [h'] at h <;> [left; right] <;> linarith
      · have hc0 : c = 0 := (mul_eq_zero.mp h).resolve_right hk
        rcases hcn with h' | h' <;> rw [hc0, zero_smul] at h' <;> norm_num at h'
      · rcases hαk with h' | h' <;> rw [h'] at h <;> [right; left] <;> linarith⟩
/-- Membership criterion for `typeBSystem n`. -/
@[simp] theorem mem_typeBSystem_roots (n : ℕ) {α : EuclideanSpace ℝ (Fin n)} :
    α ∈ (typeBSystem n).roots ↔
      (∀ k, α k = -1 ∨ α k = 0 ∨ α k = 1) ∧ (‖α‖ ^ 2 = 1 ∨ ‖α‖ ^ 2 = 2) := mem_typeB_iff α
/-- Concrete witness for `B_2`: `8` roots, `4` positive roots, longest element of length `4`. -/
theorem typeBSystem_two_witness :
    let R := typeBSystem 2; let γ : EuclideanSpace ℝ (Fin 2) := !₂[2, 1]
    ∃ hγ : R.IsRegular γ, R.roots.card = 8 ∧ (R.posRoots γ).card = 4 ∧
      R.reflectionLength γ (R.longestElement hγ).1 = 4 := by
  intro R γ
  have hcard : R.roots.card = 8 :=
    (Finset.card_image_of_injective _ toTypeBVec_inj).trans (by decide)
  have hγ : R.IsRegular γ := fun α hα ↦ by
    change α ∈ (typeBIdx 2).image toTypeBVec at hα
    rcases Finset.mem_image.mp hα with ⟨f, hf, rfl⟩
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [toTypeBVec, RCLike.inner_apply, conj_trivial, γ, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hf0 := (Finset.mem_filter.mp hf).2
    have h01 : f 0 ≠ 1 ∨ f 1 ≠ 1 := by
      by_contra! h; rw [Fin.sum_univ_two, h.1, h.2] at hf0; norm_num at hf0
    generalize f 0 = a at h01 ⊢; generalize f 1 = b at h01 ⊢
    fin_cases a <;> fin_cases b <;> simp [sgn3] at h01 ⊢ <;> norm_num
  have hpos : (R.posRoots γ).card = 4 := by
    have h2 := R.two_mul_card_posRoots hγ; rw [hcard] at h2; omega
  exact ⟨hγ, hcard, hpos, (R.reflectionLength_longestElement hγ).trans hpos⟩
end Witnesses
end LinearAlgebra.JordanIBNReflection
