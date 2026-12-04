module

public import Mathlib.Analysis.Convex.Cone.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff

/-!
# Relative Cone Interiors, Cone Order Intervals, and Compact-Set Monotone Curves

Foundational cone-order infrastructure on real topological vector spaces relative to a tangent
difference subspace `V : Submodule ℝ E`: relative cone interiors `Dynamics.relConeInterior`,
basepoint-free affine relative interiors `Dynamics.relInteriorAffine`, cone order intervals
`Dynamics.coneIcc`, finite-spanning relative-interior witnesses, and compact-set convergence and
monotone squeeze theorems for cone-monotone curves without cone-normality or finite-dimensionality
restrictions.

## Main declarations

- `Dynamics.coneIcc`, `Dynamics.mem_coneIcc_iff`, `Dynamics.coneIcc_self`,
  `Dynamics.coneIcc_nonempty_iff`, `Dynamics.convex_coneIcc`, `Dynamics.isClosed_coneIcc`,
  `Dynamics.isCompact_coneIcc`:
  cone order intervals `[x, y]_{K, D} = {z ∈ D | z - x ∈ K ∧ y - z ∈ K}`.
- `Dynamics.relConeInterior`, `Dynamics.mem_relConeInterior_iff`,
  `Dynamics.relConeInterior_subset_cone`, `Dynamics.relConeInterior_subset_submodule`,
  `Dynamics.not_zero_mem_relConeInterior`, `Dynamics.add_mem_relConeInterior_left`,
  `Dynamics.add_mem_relConeInterior_right`, `Dynamics.smul_mem_relConeInterior`,
  `Dynamics.convex_relConeInterior`, `Dynamics.sum_mem_relConeInterior_of_span`:
  relative topological interior of a pointed cone `K` inside `V : Submodule ℝ E`.
- `Dynamics.relInteriorAffine`, `Dynamics.mem_relInteriorAffine_iff`,
  `Dynamics.relInteriorAffine_subset`, `Dynamics.relInteriorAffine_top`,
  `Dynamics.isOpen_subtype_relInteriorAffine`:
  basepoint-free affine relative interior of a domain `D : Set E` parallel to `V`.
- `Dynamics.exists_tendsto_of_cone_monotone`, `Dynamics.exists_tendsto_of_cone_antitone`,
  `Dynamics.tendsto_of_cone_squeeze`:
  compact-set convergence and monotone squeeze for curves ordered by a closed proper pointed cone in
  any Hausdorff real topological vector space.
-/

@[expose] public section

open Filter Set Topology
open scoped Pointwise

namespace Dynamics

section AlgebraicConeIcc

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Cone order interval `[x, y]_{K, D} = {z ∈ D | z - x ∈ K ∧ y - z ∈ K}`. -/
def coneIcc (K : PointedCone ℝ E) (D : Set E) (x y : E) : Set E :=
  {z ∈ D | z - x ∈ K ∧ y - z ∈ K}

@[simp, grind =]
theorem mem_coneIcc_iff {K : PointedCone ℝ E} {D : Set E} {x y z : E} :
    z ∈ coneIcc K D x y ↔ z ∈ D ∧ z - x ∈ K ∧ y - z ∈ K :=
  Iff.rfl

theorem coneIcc_subset (K : PointedCone ℝ E) (D : Set E) (x y : E) :
    coneIcc K D x y ⊆ D :=
  fun _ hz ↦ hz.1

theorem left_mem_coneIcc {K : PointedCone ℝ E} {D : Set E} {x y : E}
    (hx : x ∈ D) (hxy : y - x ∈ K) : x ∈ coneIcc K D x y :=
  ⟨hx, by simp, hxy⟩

theorem right_mem_coneIcc {K : PointedCone ℝ E} {D : Set E} {x y : E}
    (hy : y ∈ D) (hxy : y - x ∈ K) : y ∈ coneIcc K D x y :=
  ⟨hy, hxy, by simp⟩

theorem coneIcc_nonempty_iff {K : PointedCone ℝ E} {D : Set E} {x y : E}
    (hx : x ∈ D) : (coneIcc K D x y).Nonempty ↔ y - x ∈ K := by
  constructor
  · rintro ⟨z, -, hzx, hyz⟩
    simpa [sub_add_sub_cancel] using K.add_mem hyz hzx
  · exact fun hxy ↦ ⟨x, left_mem_coneIcc hx hxy⟩

theorem eq_of_sub_mem_of_proper {K : PointedCone ℝ E}
    (hproper : (K : Set E) ∩ -(K : Set E) = {0})
    {x y : E} (hxy : y - x ∈ K) (hyx : x - y ∈ K) : x = y := by
  have hmem : y - x ∈ (K : Set E) ∩ -(K : Set E) := ⟨hxy, by simpa using hyx⟩
  rw [hproper, mem_singleton_iff] at hmem
  exact (sub_eq_zero.mp hmem).symm

theorem eq_of_sub_mem_of_inf_neg_eq_bot {K : PointedCone ℝ E} (hproper : K ⊓ -K = ⊥)
    {x y : E} (hxy : y - x ∈ K) (hyx : x - y ∈ K) : x = y := by
  have hmem : y - x ∈ (K ⊓ -K : PointedCone ℝ E) :=
    Submodule.mem_inf.mpr ⟨hxy, Submodule.mem_neg.mpr (by simpa using hyx)⟩
  rw [hproper, Submodule.mem_bot] at hmem
  exact (sub_eq_zero.mp hmem).symm

@[simp]
theorem coneIcc_self {K : PointedCone ℝ E} (hproper : K ⊓ -K = ⊥) {D : Set E} {x : E}
    (hx : x ∈ D) : coneIcc K D x x = {x} := by
  ext z
  constructor
  · rintro ⟨-, hzx, hxz⟩
    exact mem_singleton_iff.mpr (eq_of_sub_mem_of_inf_neg_eq_bot hproper hzx hxz).symm
  · rintro rfl
    exact ⟨hx, by simp, by simp⟩

theorem convex_coneIcc {K : PointedCone ℝ E} {D : Set E} (hD : Convex ℝ D) (x y : E) :
    Convex ℝ (coneIcc K D x y) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  refine ⟨hD hz₁.1 hz₂.1 ha hb hab, ?_, ?_⟩
  · have h1 : a • z₁ + b • z₂ - x = a • (z₁ - x) + b • (z₂ - x) := by
      calc
        a • z₁ + b • z₂ - x = a • z₁ + b • z₂ - (a + b) • x := by rw [hab, one_smul]
        _ = a • (z₁ - x) + b • (z₂ - x) := by
          rw [add_smul, smul_sub, smul_sub]
          abel
    rw [h1]
    exact K.add_mem (K.smul_mem ha hz₁.2.1) (K.smul_mem hb hz₂.2.1)
  · have h2 : y - (a • z₁ + b • z₂) = a • (y - z₁) + b • (y - z₂) := by
      calc
        y - (a • z₁ + b • z₂) = (a + b) • y - (a • z₁ + b • z₂) := by rw [hab, one_smul]
        _ = a • (y - z₁) + b • (y - z₂) := by
          rw [add_smul, smul_sub, smul_sub]
          abel
    rw [h2]
    exact K.add_mem (K.smul_mem ha hz₁.2.2) (K.smul_mem hb hz₂.2.2)

end AlgebraicConeIcc

section TopologicalVectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- Relative topological interior of a pointed cone `K` inside a linear subspace
`V : Submodule ℝ E`: vectors `v ∈ V` admitting an ambient open neighborhood `U` with
`U ∩ V ⊆ K`. -/
def relConeInterior (K : PointedCone ℝ E) (V : Submodule ℝ E) : Set E :=
  {v ∈ (V : Set E) | ∃ U : Set E, IsOpen U ∧ v ∈ U ∧ U ∩ (V : Set E) ⊆ (K : Set E)}

@[simp, grind =]
theorem mem_relConeInterior_iff {K : PointedCone ℝ E} {V : Submodule ℝ E} {v : E} :
    v ∈ relConeInterior K V ↔
      v ∈ V ∧ ∃ U : Set E, IsOpen U ∧ v ∈ U ∧ U ∩ (V : Set E) ⊆ (K : Set E) :=
  Iff.rfl

theorem relConeInterior_subset_submodule (K : PointedCone ℝ E) (V : Submodule ℝ E) :
    relConeInterior K V ⊆ (V : Set E) :=
  fun _ hv ↦ hv.1

theorem relConeInterior_subset_cone (K : PointedCone ℝ E) (V : Submodule ℝ E) :
    relConeInterior K V ⊆ (K : Set E) := by
  rintro v ⟨hvV, U, -, hvU, hUV⟩
  exact hUV ⟨hvU, hvV⟩

theorem exists_open_subset_relConeInterior {K : PointedCone ℝ E} {V : Submodule ℝ E} {v : E}
    (hv : v ∈ relConeInterior K V) :
    ∃ U : Set E, IsOpen U ∧ v ∈ U ∧ U ∩ (V : Set E) ⊆ relConeInterior K V := by
  rcases hv with ⟨-, U, hU, hvU, hUV⟩
  exact ⟨U, hU, hvU, fun w ⟨hwU, hwV⟩ ↦ ⟨hwV, U, hU, hwU, hUV⟩⟩

theorem isOpen_subtype_relConeInterior (K : PointedCone ℝ E) (V : Submodule ℝ E) :
    IsOpen {v : ↥V | (v : E) ∈ relConeInterior K V} := by
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨v, hvV⟩ hv
  rcases exists_open_subset_relConeInterior hv with ⟨U, hU, hvU, hUV⟩
  exact ⟨Subtype.val ⁻¹' U, fun w hw ↦ hUV ⟨hw, w.2⟩, hU.preimage continuous_subtype_val, hvU⟩

@[simp]
theorem relConeInterior_top (K : PointedCone ℝ E) :
    relConeInterior K ⊤ = interior (K : Set E) := by
  ext v
  simp only [mem_relConeInterior_iff, Submodule.mem_top, true_and, mem_interior]
  exact ⟨fun ⟨U, hU, hvU, hUK⟩ ↦ ⟨U, fun w hw ↦ hUK ⟨hw, trivial⟩, hU, hvU⟩,
    fun ⟨U, hUK, hU, hvU⟩ ↦ ⟨U, hU, hvU, inter_subset_left.trans hUK⟩⟩

/-- Basepoint-free affine relative interior of a set `D ⊆ E` parallel to a linear subspace `V`:
points `x ∈ D` admitting an ambient open neighborhood `U` such that every `y ∈ U` with `y - x ∈ V`
belongs to `D`. -/
def relInteriorAffine (V : Submodule ℝ E) (D : Set E) : Set E :=
  {x ∈ D | ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, y - x ∈ V → y ∈ D}

@[simp, grind =]
theorem mem_relInteriorAffine_iff {V : Submodule ℝ E} {D : Set E} {x : E} :
    x ∈ relInteriorAffine V D ↔
      x ∈ D ∧ ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, y - x ∈ V → y ∈ D :=
  Iff.rfl

theorem relInteriorAffine_subset (V : Submodule ℝ E) (D : Set E) :
    relInteriorAffine V D ⊆ D :=
  fun _ hx ↦ hx.1

@[simp]
theorem relInteriorAffine_top (D : Set E) :
    relInteriorAffine ⊤ D = interior D := by
  ext x
  simp only [mem_relInteriorAffine_iff, Submodule.mem_top, forall_true_left, mem_interior]
  constructor
  · rintro ⟨-, U, hU, hxU, hUD⟩
    exact ⟨U, hUD, hU, hxU⟩
  · rintro ⟨U, hUD, hU, hxU⟩
    exact ⟨hUD hxU, U, hU, hxU, fun y hy ↦ hUD hy⟩

theorem isOpen_subtype_relInteriorAffine {V : Submodule ℝ E} {D : Set E}
    (hDV : ∀ a ∈ D, ∀ b ∈ D, b - a ∈ V) :
    IsOpen {x : ↥D | (x : E) ∈ relInteriorAffine V D} := by
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨x, hxD⟩ ⟨-, U, hU, hxU, hUD⟩
  refine ⟨Subtype.val ⁻¹' U, ?_, hU.preimage continuous_subtype_val, hxU⟩
  rintro ⟨z, hzD⟩ hzU
  refine ⟨hzD, U, hU, hzU, fun y hyU hyz ↦ hUD y hyU ?_⟩
  have hzx : z - x ∈ V := hDV x hxD z hzD
  simpa [sub_add_sub_cancel] using V.add_mem hyz hzx

section ContinuousAddGroup

variable [IsTopologicalAddGroup E]

theorem add_mem_relConeInterior_left {K : PointedCone ℝ E} {V : Submodule ℝ E} {u v : E}
    (huK : u ∈ K) (huV : u ∈ V) (hv : v ∈ relConeInterior K V) :
    u + v ∈ relConeInterior K V := by
  rcases hv with ⟨hvV, U, hU, hvU, hUV⟩
  refine ⟨V.add_mem huV hvV, (u + ·) '' U, isOpenMap_add_left u U hU, ⟨v, hvU, rfl⟩, ?_⟩
  rintro z ⟨⟨w, hwU, rfl⟩, hzV⟩
  have hwV : w ∈ V := by simpa using V.sub_mem hzV huV
  exact K.add_mem huK (hUV ⟨hwU, hwV⟩)

theorem add_mem_relConeInterior_right {K : PointedCone ℝ E} {V : Submodule ℝ E} {u v : E}
    (hu : u ∈ relConeInterior K V) (hvK : v ∈ K) (hvV : v ∈ V) :
    u + v ∈ relConeInterior K V := by
  rw [add_comm]
  exact add_mem_relConeInterior_left hvK hvV hu

theorem isClosed_coneIcc {K : PointedCone ℝ E} (hK : IsClosed (K : Set E)) {D : Set E}
    (hD : IsClosed D) (x y : E) : IsClosed (coneIcc K D x y) := by
  have h1 : IsClosed {z : E | z - x ∈ (K : Set E)} :=
    hK.preimage (continuous_id.sub continuous_const)
  have h2 : IsClosed {z : E | y - z ∈ (K : Set E)} :=
    hK.preimage (continuous_const.sub continuous_id)
  exact hD.inter (h1.inter h2)

theorem isCompact_coneIcc {K : PointedCone ℝ E} (hK : IsClosed (K : Set E)) {D : Set E}
    (hD : IsCompact D) (x y : E) : IsCompact (coneIcc K D x y) := by
  have h1 : IsClosed {z : E | z - x ∈ (K : Set E)} :=
    hK.preimage (continuous_id.sub continuous_const)
  have h2 : IsClosed {z : E | y - z ∈ (K : Set E)} :=
    hK.preimage (continuous_const.sub continuous_id)
  exact hD.inter_right (h1.inter h2)

section ContinuousSMul

variable [ContinuousSMul ℝ E]

omit [IsTopologicalAddGroup E] in
theorem smul_mem_relConeInterior {K : PointedCone ℝ E} {V : Submodule ℝ E} {c : ℝ}
    (hc : 0 < c) {v : E} (hv : v ∈ relConeInterior K V) :
    c • v ∈ relConeInterior K V := by
  rcases hv with ⟨hvV, U, hU, hvU, hUV⟩
  have hne : c ≠ 0 := hc.ne'
  refine ⟨V.smul_mem c hvV, (c⁻¹ • ·) ⁻¹' U,
    hU.preimage (continuous_const_smul c⁻¹), ?_, ?_⟩
  · simpa [inv_smul_smul₀ hne] using hvU
  · rintro w ⟨hwU, hwV⟩
    have hmem : c⁻¹ • w ∈ (K : Set E) := hUV ⟨hwU, V.smul_mem c⁻¹ hwV⟩
    have hc_mem : c • (c⁻¹ • w) ∈ K := K.smul_mem hc.le hmem
    simpa [smul_inv_smul₀ hne] using hc_mem

theorem convex_relConeInterior (K : PointedCone ℝ E) (V : Submodule ℝ E) :
    Convex ℝ (relConeInterior K V) := by
  intro v₁ hv₁ v₂ hv₂ a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab
    subst hab
    simpa using hv₂
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp only [add_zero] at hab
      subst hab
      simpa using hv₁
    · exact add_mem_relConeInterior_right (smul_mem_relConeInterior ha_pos hv₁)
        (K.smul_mem hb (relConeInterior_subset_cone K V hv₂))
        (V.smul_mem b hv₂.1)

omit [IsTopologicalAddGroup E] in
theorem not_zero_mem_relConeInterior {K : PointedCone ℝ E} (hproper : K ⊓ -K = ⊥)
    {V : Submodule ℝ E} (hV : ∃ w ∈ V, w ≠ 0) :
    (0 : E) ∉ relConeInterior K V := by
  rintro ⟨-, U, hU, h0U, hUV⟩
  rcases hV with ⟨w, hwV, hw0⟩
  have hcont_pos : Continuous (fun t : ℝ ↦ t • w) := continuous_id.smul continuous_const
  have hcont_neg : Continuous (fun t : ℝ ↦ (-t) • w) := continuous_id.neg.smul continuous_const
  have hev_pos : ∀ᶠ t : ℝ in nhds 0, t • w ∈ U :=
    hcont_pos.continuousAt.eventually (hU.mem_nhds (by simpa using h0U))
  have hev_neg : ∀ᶠ t : ℝ in nhds 0, (-t) • w ∈ U :=
    hcont_neg.continuousAt.eventually (hU.mem_nhds (by simpa using h0U))
  rcases Metric.eventually_nhds_iff.mp (hev_pos.and hev_neg) with ⟨ε, hε, hball⟩
  have hhalf_pos : 0 < ε / 2 := half_pos hε
  have hhalf_mem : dist (ε / 2) 0 < ε := by
    rw [Real.dist_0_eq_abs, abs_of_pos hhalf_pos]
    exact half_lt_self hε
  obtain ⟨hposU, hnegU⟩ := hball hhalf_mem
  have hposK : (ε / 2) • w ∈ K := hUV ⟨hposU, V.smul_mem (ε / 2) hwV⟩
  have hnegK : (-(ε / 2)) • w ∈ K := hUV ⟨hnegU, V.smul_mem (-(ε / 2)) hwV⟩
  have heq : (0 : E) = (ε / 2) • w := by
    apply eq_of_sub_mem_of_inf_neg_eq_bot hproper
    · simpa using hposK
    · simpa [neg_smul] using hnegK
  exact hw0 ((smul_eq_zero.mp heq.symm).resolve_left hhalf_pos.ne')

omit [IsTopologicalAddGroup E] in
theorem ne_zero_of_mem_relConeInterior {K : PointedCone ℝ E} (hproper : K ⊓ -K = ⊥)
    {V : Submodule ℝ E} (hV : ∃ w ∈ V, w ≠ 0) {v : E}
    (hv : v ∈ relConeInterior K V) : v ≠ 0 :=
  fun h ↦ not_zero_mem_relConeInterior hproper hV (h ▸ hv)

/-- If a finite family `b : ι → E` inside a pointed cone `K ⊆ V` spans a finite-dimensional
subspace `V` over `ℝ`, then `∑ i, b i` lies in `relConeInterior K V`. -/
theorem sum_mem_relConeInterior_of_span [T2Space E] {K : PointedCone ℝ E} {V : Submodule ℝ E}
    [FiniteDimensional ℝ V] (hKV : (K : Set E) ⊆ V) {ι : Type*} [Fintype ι]
    {b : ι → E} (hb : ∀ i, b i ∈ K)
    (hspan : ∀ v ∈ V, ∃ c : ι → ℝ, ∑ i, c i • b i = v) :
    (∑ i, b i) ∈ relConeInterior K V := by
  let T : (ι → ℝ) →ₗ[ℝ] V :=
    { toFun := fun c ↦ ⟨∑ i, c i • b i,
        Submodule.sum_mem V (fun i _ ↦ V.smul_mem (c i) (hKV (hb i)))⟩
      map_add' := fun c₁ c₂ ↦ by
        ext
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        ext
        simp [mul_smul, Finset.smul_sum] }
  have hsurj : Function.Surjective T := by
    rintro ⟨v, hv⟩
    rcases hspan v hv with ⟨c, hc⟩
    exact ⟨c, Subtype.ext hc⟩
  obtain ⟨R, hTR⟩ := Module.projective_lifting_property T LinearMap.id hsurj
  have hR_cont : Continuous R := LinearMap.continuous_of_finiteDimensional R
  let v₀ : V := T (fun _ ↦ 1)
  let O : Set V := ⋂ i : ι, {v : V | 0 < 1 + R (v - v₀) i}
  have hO_open : IsOpen O := isOpen_iInter_of_finite fun i ↦
    isOpen_lt continuous_const (continuous_const.add
      ((continuous_apply i).comp (hR_cont.comp (continuous_id.sub continuous_const))))
  have hv₀_mem : v₀ ∈ O := by
    refine mem_iInter.mpr fun i ↦ ?_
    change 0 < 1 + R (v₀ - v₀) i
    simp
  rcases isOpen_induced_iff.mp hO_open with ⟨U, hU, hpre⟩
  refine ⟨Submodule.sum_mem V (fun i _ ↦ hKV (hb i)), U, hU, ?_, ?_⟩
  · have : v₀ ∈ Subtype.val ⁻¹' U := by
      rw [hpre]
      exact hv₀_mem
    simpa [v₀, T] using this
  · rintro u ⟨huU, huV⟩
    let v : V := ⟨u, huV⟩
    have hvO : v ∈ O := by
      rw [← hpre]
      exact huU
    let c : ι → ℝ := fun i ↦ 1 + R (v - v₀) i
    have hc_pos : ∀ i, 0 < c i := fun i ↦ mem_iInter.mp hvO i
    have hTc : T c = v := by
      have hsplit : c = (fun _ ↦ (1 : ℝ)) + R (v - v₀) := rfl
      have hTRv : T (R (v - v₀)) = v - v₀ := LinearMap.congr_fun hTR (v - v₀)
      calc
        T c = T (fun _ ↦ 1) + T (R (v - v₀)) := by rw [hsplit, map_add]
        _ = v₀ + (v - v₀) := by rw [hTRv]
        _ = v := add_sub_cancel _ _
    have hu_eq : ∑ i, c i • b i = u := congrArg Subtype.val hTc
    rw [← hu_eq]
    exact Submodule.sum_mem K (fun i _ ↦ K.smul_mem (hc_pos i).le (hb i))

end ContinuousSMul

section CompactMonotoneCurves

/-- **Compact-set $K$-nondecreasing curve convergence**: in any Hausdorff real topological vector
space, a curve `u : ℝ → E` valued in a compact set `D` on `[t₀, +∞)` that is nondecreasing with
respect to a closed proper pointed cone `K` converges as `t → +∞` to a point `e ∈ D` dominating
all `u s` (`s ≥ t₀`). -/
theorem exists_tendsto_of_cone_monotone {K : PointedCone ℝ E} (hK_closed : IsClosed (K : Set E))
    (hK_proper : K ⊓ -K = ⊥) {D : Set E} (hD : IsCompact D) {u : ℝ → E} {t₀ : ℝ}
    (huD : ∀ t ≥ t₀, u t ∈ D)
    (hmono : ∀ ⦃s t : ℝ⦄, t₀ ≤ s → s ≤ t → u t - u s ∈ K) :
    ∃ e ∈ D, Tendsto u atTop (nhds e) ∧ ∀ s ≥ t₀, e - u s ∈ K := by
  have hevD : ∀ᶠ t in atTop, u t ∈ D := (eventually_ge_atTop t₀).mono huD
  have : NeBot (map u atTop) := Filter.map_neBot
  obtain ⟨e, heD, he_cl⟩ := hD (Filter.le_principal_iff.mpr (mem_map.mpr hevD))
  have hdom_cluster : ∀ {q : E}, MapClusterPt q atTop u → ∀ s ≥ t₀, q - u s ∈ K := by
    intro q hq s hs
    have hclosed_up : IsClosed {z : E | z - u s ∈ (K : Set E)} :=
      hK_closed.preimage (continuous_id.sub continuous_const)
    refine hclosed_up.mem_of_mapClusterPt hq ?_
    exact (eventually_ge_atTop s).mono (fun t hst ↦ hmono hs hst)
  have he_dom : ∀ s ≥ t₀, e - u s ∈ K := hdom_cluster he_cl
  refine ⟨e, heD, hD.tendsto_nhds_of_unique_mapClusterPt hevD (fun q _ hq ↦ ?_), he_dom⟩
  have hclosed_down : IsClosed {z : E | e - z ∈ (K : Set E)} :=
    hK_closed.preimage (continuous_const.sub continuous_id)
  have heq_sub : e - q ∈ K :=
    hclosed_down.mem_of_mapClusterPt hq ((eventually_ge_atTop t₀).mono he_dom)
  have hqe_sub : q - e ∈ K := by
    refine (hK_closed.preimage (continuous_const.sub continuous_id)).mem_of_mapClusterPt he_cl ?_
    exact (eventually_ge_atTop t₀).mono (hdom_cluster hq)
  exact eq_of_sub_mem_of_inf_neg_eq_bot hK_proper heq_sub hqe_sub

/-- **Compact-set $K$-nonincreasing curve convergence**: a curve `u : ℝ → E` valued in compact `D`
on `[t₀, +∞)` that is nonincreasing with respect to a closed proper pointed cone `K` converges as
`t → +∞` to a point `e ∈ D` bounded above by all `u s` (`s ≥ t₀`). -/
theorem exists_tendsto_of_cone_antitone {K : PointedCone ℝ E} (hK_closed : IsClosed (K : Set E))
    (hK_proper : K ⊓ -K = ⊥) {D : Set E} (hD : IsCompact D) {u : ℝ → E} {t₀ : ℝ}
    (huD : ∀ t ≥ t₀, u t ∈ D)
    (hanti : ∀ ⦃s t : ℝ⦄, t₀ ≤ s → s ≤ t → u s - u t ∈ K) :
    ∃ e ∈ D, Tendsto u atTop (nhds e) ∧ ∀ s ≥ t₀, u s - e ∈ K := by
  have hneg_closed : IsClosed ((-K : PointedCone ℝ E) : Set E) := by
    change IsClosed (-(K : Set E))
    exact hK_closed.neg
  have hneg_proper : (-K) ⊓ -(-K) = ⊥ := by
    rw [neg_neg, inf_comm]
    exact hK_proper
  obtain ⟨e, heD, htend, hdom⟩ := exists_tendsto_of_cone_monotone hneg_closed hneg_proper hD huD
    (fun s t hs hst ↦ Submodule.mem_neg.mpr (by simpa using hanti hs hst))
  exact ⟨e, heD, htend, fun s hs ↦ by simpa using Submodule.mem_neg.mp (hdom s hs)⟩

/-- **Compact-set cone monotone squeeze**: if `a t → e`, `b t → e`, and `u t` eventually lies in a
compact set `D` with `u t - a t ∈ K` and `b t - u t ∈ K` for a closed proper pointed cone `K`,
then `u t → e`. -/
theorem tendsto_of_cone_squeeze {K : PointedCone ℝ E} (hK_closed : IsClosed (K : Set E))
    (hK_proper : K ⊓ -K = ⊥) {D : Set E} (hD : IsCompact D) {a u b : ℝ → E} {e : E}
    (ha : Tendsto a atTop (nhds e)) (hb : Tendsto b atTop (nhds e))
    (huD : ∀ᶠ t in atTop, u t ∈ D)
    (hau : ∀ᶠ t in atTop, u t - a t ∈ K)
    (hub : ∀ᶠ t in atTop, b t - u t ∈ K) :
    Tendsto u atTop (nhds e) := by
  refine hD.tendsto_nhds_of_unique_mapClusterPt huD fun q _ hq ↦ ?_
  let L : Filter ℝ := comap u (nhds q) ⊓ atTop
  have : NeBot L := by
    refine ⟨fun hbot ↦ hq.ne ?_⟩
    rw [← empty_mem_iff_bot] at hbot ⊢
    rcases mem_inf_iff.mp hbot with ⟨s₁, hs₁, s₂, hs₂, hdisj⟩
    rcases mem_comap.mp hs₁ with ⟨V₁, hV₁, hsub₁⟩
    refine mem_inf_iff.mpr ⟨V₁, hV₁, V₁ᶜ, ?_, (inter_compl_self V₁).symm⟩
    refine mem_map.mpr (Filter.mem_of_superset hs₂ fun t ht hmem ↦ ?_)
    exact Set.notMem_empty t (hdisj ▸ ⟨hsub₁ hmem, ht⟩)
  have huL : Tendsto u L (nhds q) := tendsto_comap.mono_left inf_le_left
  have haL : Tendsto a L (nhds e) := ha.mono_left inf_le_right
  have hbL : Tendsto b L (nhds e) := hb.mono_left inf_le_right
  have hq_sub_e : q - e ∈ K :=
    hK_closed.mem_of_tendsto (huL.sub haL) (hau.filter_mono inf_le_right)
  have he_sub_q : e - q ∈ K :=
    hK_closed.mem_of_tendsto (hbL.sub huL) (hub.filter_mono inf_le_right)
  exact eq_of_sub_mem_of_inf_neg_eq_bot hK_proper he_sub_q hq_sub_e

end CompactMonotoneCurves

end ContinuousAddGroup

end TopologicalVectorSpace

end Dynamics
