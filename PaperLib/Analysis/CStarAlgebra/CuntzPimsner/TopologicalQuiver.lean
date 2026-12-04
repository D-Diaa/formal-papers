/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.IsLocalHomeomorph

import Mathlib.Analysis.Complex.Norm
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Topology.PartitionOfUnity

/-!
# Topological Quivers, Vertex Partitions, Morphisms, and Partition Helpers

Foundational infrastructure for topological quivers (Muhly–Tomforde) and their
$C^*$-correspondence prerequisites. All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.IsLocalHomeomorphAt`: pointwise local homeomorphism predicate
  `IsLocalHomeomorphOn f {x}`.
* `PaperLib.TopologicalQuiver`: bundled second-countable locally compact Hausdorff vertex and edge
  spaces, continuous source and continuous open range maps, and a continuous $r$-system of Radon
  fiber measures `fiberMeasure` supported on the range fibers.
* `PaperLib.TopologicalQuiver.edgeIntegral`, `PaperLib.TopologicalQuiver.integralCC`,
  `PaperLib.TopologicalQuiver.innerFun`: fiberwise integral on edges and the
  `C₀(E.Vertex, ℂ)`-valued inner product on `C_c(E.Edge, ℂ)`.
* `PaperLib.TopologicalQuiver.sinkSet`, `PaperLib.TopologicalQuiver.finSet`,
  `PaperLib.TopologicalQuiver.regSet`, `PaperLib.TopologicalQuiver.singSet`: vertex
  classification into sinks, finite receivers, regular vertices, and singular vertices.
* `PaperLib.TopologicalQuiver.Hom`, `PaperLib.TopologicalQuiver.Hom.id`,
  `PaperLib.TopologicalQuiver.Hom.comp`, `PaperLib.TopologicalQuiver.instCategory`: quiver
  morphisms and the category of topological quivers ($\mathbf{Q}$).
* `PaperLib.TopologicalQuiver.unitLoopQuiver`,
  `PaperLib.TopologicalQuiver.isolatedVertexQuiver`,
  `PaperLib.TopologicalQuiver.twoVertexQuiver`: concrete topological quiver witnesses.

## Main results

* `PaperLib.TopologicalQuiver.fiberMeasure_compl_range_preimage`,
  `PaperLib.TopologicalQuiver.edgeIntegral_eq_setIntegral`,
  `PaperLib.TopologicalQuiver.integrable_of_compactlySupported`,
  `PaperLib.TopologicalQuiver.innerFun_self_nonneg_apply`,
  `PaperLib.TopologicalQuiver.innerFun_self_eq_zero_iff`: fiber restriction, integrability,
  and positive definiteness of the fiber inner product.
* `PaperLib.TopologicalQuiver.isLocalHomeomorphAt_range_iff_exists_injOn`,
  `PaperLib.TopologicalQuiver.mem_finSet_iff_isLocalHomeomorph_restrict`,
  `PaperLib.TopologicalQuiver.isOpen_sinkSet`, `PaperLib.TopologicalQuiver.isOpen_finSet`,
  `PaperLib.TopologicalQuiver.isOpen_regSet`, `PaperLib.TopologicalQuiver.isClosed_singSet`,
  `PaperLib.TopologicalQuiver.regSet_subset_finSet`,
  `PaperLib.TopologicalQuiver.disjoint_regSet_sinkSet`,
  `PaperLib.TopologicalQuiver.source_preimage_nonempty_of_mem_regSet`: topological and fiber
  properties of the vertex partition.
* `PaperLib.TopologicalQuiver.exists_compactlySupported_norm_sub_lt`,
  `PaperLib.TopologicalQuiver.exists_compactlySupported_partitionOfUnity`: locally compact
  Hausdorff approximation and finite compactly supported partitions of unity.
* `PaperLib.TopologicalQuiver.fiberMeasure_singleton_pos`,
  `PaperLib.TopologicalQuiver.fiberMeasure_singleton_lt_top`,
  `PaperLib.TopologicalQuiver.edgeIntegral_eq_atom_mul`,
  `PaperLib.TopologicalQuiver.continuousOn_fiberMeasure_singleton_toReal`: fiber-atom
  positivity, finiteness, collapse formula, and continuity on local-injectivity opens.

## References

* P. S. Muhly and M. Tomforde, "Topological Quivers", *International Journal of Mathematics*
  **16** (2005), 693–755, doi:10.1142/s0129167x05003077.
* P. S. Muhly and M. Tomforde, "Adding tails to $C^*$-correspondences", *Documenta Mathematica*
  **9** (2004), 79–106, doi:10.4171/dm/158.
* E. C. Lance, *Hilbert $C^*$-Modules*, Cambridge University Press, 1995,
  doi:10.1017/cbo9780511526206.
* B. Blackadar, *Operator Algebras*, Encyclopaedia of Mathematical Sciences, Springer, 2006,
  doi:10.1007/3-540-28517-2.
-/

public section

open CategoryTheory MeasureTheory
open scoped CompactlySupported Topology ZeroAtInfty

universe u

namespace PaperLib

/-- A map `f : X → Y` is a local homeomorphism at `x : X` if `f` is a local homeomorphism on
`{x}`, i.e., `x` lies in the source of an open partial homeomorphism agreeing with `f`. -/
@[expose]
def IsLocalHomeomorphAt {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (x : X) : Prop :=
  IsLocalHomeomorphOn f {x}

/-- A topological quiver `(E⁰, E¹, s, r, λ)` in the sense of Muhly–Tomforde, consisting of
second-countable locally compact Hausdorff vertex and edge spaces, continuous source and continuous
open range maps, and a continuous $r$-system of Radon fiber measures supported on the range
fibers. -/
structure TopologicalQuiver.{v} : Type (v + 1) where
  /-- The vertex space $E^0$. -/
  Vertex : Type v
  /-- Topology on the vertex space. -/
  [topVertex : TopologicalSpace Vertex]
  /-- Hausdorff separation on the vertex space. -/
  [t2Vertex : T2Space Vertex]
  /-- Local compactness on the vertex space. -/
  [lchVertex : LocallyCompactSpace Vertex]
  /-- Second countability on the vertex space. -/
  [scVertex : SecondCountableTopology Vertex]
  /-- The edge space $E^1$. -/
  Edge : Type v
  /-- Topology on the edge space. -/
  [topEdge : TopologicalSpace Edge]
  /-- Hausdorff separation on the edge space. -/
  [t2Edge : T2Space Edge]
  /-- Local compactness on the edge space. -/
  [lchEdge : LocallyCompactSpace Edge]
  /-- Second countability on the edge space. -/
  [scEdge : SecondCountableTopology Edge]
  /-- The source map $s : E^1 \to E^0$. -/
  source : Edge → Vertex
  /-- Continuity of the source map. -/
  continuous_source : Continuous source
  /-- The range map $r : E^1 \to E^0$. -/
  range : Edge → Vertex
  /-- Continuity of the range map. -/
  continuous_range : Continuous range
  /-- Openness of the range map. -/
  isOpenMap_range : IsOpenMap range
  /-- The family of Borel fiber measures $\{\lambda^v\}_{v \in E^0}$ on $E^1$. -/
  fiberMeasure : Vertex → @MeasureTheory.Measure Edge (borel Edge)
  /-- Each fiber measure is finite on compact subsets of $E^1$. -/
  isFiniteMeasureOnCompacts_fiberMeasure :
    ∀ v, @MeasureTheory.IsFiniteMeasureOnCompacts Edge (borel Edge) _ (fiberMeasure v)
  /-- Each fiber measure $\lambda^v$ has support $r^{-1}(\{v\})$. -/
  support_fiberMeasure :
    ∀ v, @MeasureTheory.Measure.support Edge _ (borel Edge) (fiberMeasure v) = range ⁻¹' {v}
  /-- Integrating any $C_c(E^1, \mathbb{C})$ function against the fiber measures yields a
  continuous function on $E^0$. -/
  continuous_integral :
    ∀ ξ : C_c(Edge, ℂ),
      Continuous (fun v ↦ @MeasureTheory.integral Edge ℂ _ _ (borel Edge) (fiberMeasure v) ξ)
  /-- Integrating any $C_c(E^1, \mathbb{C})$ function against the fiber measures yields a
  compactly supported function on $E^0$. -/
  hasCompactSupport_integral :
    ∀ ξ : C_c(Edge, ℂ),
      HasCompactSupport
        (fun v ↦ @MeasureTheory.integral Edge ℂ _ _ (borel Edge) (fiberMeasure v) ξ)

namespace TopologicalQuiver

section Instances

variable (E : TopologicalQuiver.{u})

/-- Topological space instance on the vertex space of a topological quiver. -/
instance instTopologicalSpaceVertex : TopologicalSpace E.Vertex := E.topVertex

/-- Hausdorff space instance on the vertex space of a topological quiver. -/
instance instT2SpaceVertex : T2Space E.Vertex := E.t2Vertex

/-- Locally compact space instance on the vertex space of a topological quiver. -/
instance instLocallyCompactSpaceVertex : LocallyCompactSpace E.Vertex := E.lchVertex

/-- Second-countable topology instance on the vertex space of a topological quiver. -/
instance instSecondCountableTopologyVertex : SecondCountableTopology E.Vertex := E.scVertex

/-- Topological space instance on the edge space of a topological quiver. -/
instance instTopologicalSpaceEdge : TopologicalSpace E.Edge := E.topEdge

/-- Hausdorff space instance on the edge space of a topological quiver. -/
instance instT2SpaceEdge : T2Space E.Edge := E.t2Edge

/-- Locally compact space instance on the edge space of a topological quiver. -/
instance instLocallyCompactSpaceEdge : LocallyCompactSpace E.Edge := E.lchEdge

/-- Second-countable topology instance on the edge space of a topological quiver. -/
instance instSecondCountableTopologyEdge : SecondCountableTopology E.Edge := E.scEdge

end Instances

section Integral

variable (E : TopologicalQuiver.{u})

/-- Integral of `f : E.Edge → ℂ` with respect to the fiber measure `E.fiberMeasure v`. -/
noncomputable abbrev edgeIntegral (v : E.Vertex) (f : E.Edge → ℂ) : ℂ :=
  @MeasureTheory.integral E.Edge ℂ _ _ (borel E.Edge) (E.fiberMeasure v) f

/-- Because `E.Edge` is second-countable and `E.fiberMeasure v` is supported on
`E.range ⁻¹' {v}`, the complement of the fiber has measure zero. -/
theorem fiberMeasure_compl_range_preimage (v : E.Vertex) :
    E.fiberMeasure v (E.range ⁻¹' {v})ᶜ = 0 := by
  let _ : MeasurableSpace E.Edge := borel E.Edge
  rw [← E.support_fiberMeasure v]
  exact MeasureTheory.Measure.support_mem_ae_of_isLindelof
    (HereditarilyLindelofSpace.isLindelof _)

/-- The fiber integral over `E.Edge` equals the set integral over the fiber `E.range ⁻¹' {v}`. -/
theorem edgeIntegral_eq_setIntegral (v : E.Vertex) (f : E.Edge → ℂ) :
    E.edgeIntegral v f =
      @MeasureTheory.integral E.Edge ℂ _ _ (borel E.Edge)
        (@MeasureTheory.Measure.restrict E.Edge (borel E.Edge) (E.fiberMeasure v)
          (E.range ⁻¹' {v})) f := by
  let _ : MeasurableSpace E.Edge := borel E.Edge
  have hae : ∀ᵐ e ∂(E.fiberMeasure v), e ∈ E.range ⁻¹' {v} := by
    rw [ae_iff]
    exact E.fiberMeasure_compl_range_preimage v
  rw [MeasureTheory.Measure.restrict_eq_self_of_ae_mem hae]

/-- Every compactly supported continuous function on `E.Edge` is integrable with respect to each
fiber measure `E.fiberMeasure v`. -/
theorem integrable_of_compactlySupported (ξ : C_c(E.Edge, ℂ)) (v : E.Vertex) :
    @MeasureTheory.Integrable _ _ _ _ (borel E.Edge) ξ (E.fiberMeasure v) := by
  let _ : MeasurableSpace E.Edge := borel E.Edge
  have _ : BorelSpace E.Edge := ⟨rfl⟩
  have _ : IsFiniteMeasureOnCompacts (E.fiberMeasure v) :=
    E.isFiniteMeasureOnCompacts_fiberMeasure v
  exact ξ.continuous.integrable_of_hasCompactSupport ξ.hasCompactSupport

/-- Fiberwise integration of `ξ : C_c(E.Edge, ℂ)` as a compactly supported continuous function on
`E.Vertex`. -/
noncomputable def integralCC (ξ : C_c(E.Edge, ℂ)) : C_c(E.Vertex, ℂ) where
  toFun v := E.edgeIntegral v ξ
  continuous_toFun := E.continuous_integral ξ
  hasCompactSupport' := E.hasCompactSupport_integral ξ

@[simp]
theorem integralCC_apply (ξ : C_c(E.Edge, ℂ)) (v : E.Vertex) :
    E.integralCC ξ v = E.edgeIntegral v ξ := by
  unfold integralCC; rfl

/-- The `C₀(E.Vertex, ℂ)`-valued inner product `⟨ξ, η⟩` of two compactly supported
continuous functions on edges, given at `v` by `∫ e, star (ξ e) * η e ∂(E.fiberMeasure v)`. -/
noncomputable def innerFun (ξ η : C_c(E.Edge, ℂ)) : C₀(E.Vertex, ℂ) :=
  (E.integralCC (star ξ * η) : C₀(E.Vertex, ℂ))

@[simp]
theorem innerFun_apply (ξ η : C_c(E.Edge, ℂ)) (v : E.Vertex) :
    E.innerFun ξ η v = E.edgeIntegral v (fun e ↦ star (ξ e) * η e) := by
  unfold innerFun integralCC; rfl

@[simp]
theorem innerFun_zero_left (η : C_c(E.Edge, ℂ)) : E.innerFun 0 η = 0 := by
  ext v
  simp [edgeIntegral]

@[simp]
theorem innerFun_zero_right (ξ : C_c(E.Edge, ℂ)) : E.innerFun ξ 0 = 0 := by
  ext v
  simp [edgeIntegral]

/-- Right additivity of `PaperLib.TopologicalQuiver.innerFun`. -/
theorem innerFun_add_right (ξ η₁ η₂ : C_c(E.Edge, ℂ)) :
    E.innerFun ξ (η₁ + η₂) = E.innerFun ξ η₁ + E.innerFun ξ η₂ := by
  let _ : MeasurableSpace E.Edge := borel E.Edge
  ext v
  simp only [innerFun_apply, _root_.add_apply, edgeIntegral]
  have h1 := E.integrable_of_compactlySupported (star ξ * η₁) v
  have h2 := E.integrable_of_compactlySupported (star ξ * η₂) v
  have hmul : (fun e ↦ star (ξ e) * (η₁ + η₂) e) =
      (fun e ↦ star (ξ e) * η₁ e + star (ξ e) * η₂ e) := by
    ext e; simp [mul_add]
  rw [hmul]
  exact MeasureTheory.integral_add h1 h2

/-- Right $\mathbb{C}$-linearity of `PaperLib.TopologicalQuiver.innerFun`. -/
theorem innerFun_smul_right (c : ℂ) (ξ η : C_c(E.Edge, ℂ)) :
    E.innerFun ξ (c • η) = c • E.innerFun ξ η := by
  let _ : MeasurableSpace E.Edge := borel E.Edge
  ext v
  simp only [innerFun_apply, _root_.smul_apply, smul_eq_mul, edgeIntegral]
  have hmul : (fun e ↦ star (ξ e) * (c • η) e) =
      (fun e ↦ c * (star (ξ e) * η e)) := by
    ext e; simp [mul_left_comm]
  rw [hmul, MeasureTheory.integral_const_mul]

/-- Conjugate symmetry of `PaperLib.TopologicalQuiver.innerFun`. -/
theorem star_innerFun (ξ η : C_c(E.Edge, ℂ)) :
    star (E.innerFun ξ η) = E.innerFun η ξ := by
  let _ : MeasurableSpace E.Edge := borel E.Edge
  ext v
  simp only [ZeroAtInftyContinuousMap.star_apply, innerFun_apply, edgeIntegral]
  change starRingEnd ℂ (∫ e, star (ξ e) * η e ∂E.fiberMeasure v) =
    ∫ e, star (η e) * ξ e ∂E.fiberMeasure v
  rw [← integral_conj]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun e ↦ ?_)
  simp [mul_comm]

/-- Left additivity of `PaperLib.TopologicalQuiver.innerFun`. -/
theorem innerFun_add_left (ξ₁ ξ₂ η : C_c(E.Edge, ℂ)) :
    E.innerFun (ξ₁ + ξ₂) η = E.innerFun ξ₁ η + E.innerFun ξ₂ η := by
  rw [← star_innerFun, innerFun_add_right, star_add, star_innerFun, star_innerFun]

/-- Left conjugate-linearity of `PaperLib.TopologicalQuiver.innerFun`. -/
theorem innerFun_smul_left (c : ℂ) (ξ η : C_c(E.Edge, ℂ)) :
    E.innerFun (c • ξ) η = star c • E.innerFun ξ η := by
  rw [← star_innerFun, innerFun_smul_right, star_smul, star_innerFun]

/-- For every `ξ : C_c(E.Edge, ℂ)` and `v : E.Vertex`, `E.innerFun ξ ξ v` is real and
nonnegative. -/
theorem innerFun_self_nonneg_apply (ξ : C_c(E.Edge, ℂ)) (v : E.Vertex) :
    0 ≤ (E.innerFun ξ ξ v).re ∧ (E.innerFun ξ ξ v).im = 0 := by
  let _ : MeasurableSpace E.Edge := borel E.Edge
  have hnorm : (fun e ↦ star (ξ e) * ξ e) = fun e ↦ (Complex.normSq (ξ e) : ℂ) := by
    ext e
    simpa [Complex.star_def, mul_comm] using Complex.mul_conj (ξ e)
  have hint : E.innerFun ξ ξ v =
      ((@MeasureTheory.integral E.Edge ℝ _ _ (borel E.Edge)
        (E.fiberMeasure v) (fun e ↦ Complex.normSq (ξ e)) : ℝ) : ℂ) := by
    rw [innerFun_apply, edgeIntegral, hnorm]
    exact integral_ofReal (𝕜 := ℂ) (f := fun e ↦ Complex.normSq (ξ e))
  rw [hint, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨MeasureTheory.integral_nonneg fun e ↦ Complex.normSq_nonneg (ξ e), rfl⟩

/-- Definiteness of the inner product on `C_c(E.Edge, ℂ)`:
`⟨ξ, ξ⟩ = 0` if and only if `ξ = 0`. -/
theorem innerFun_self_eq_zero_iff (ξ : C_c(E.Edge, ℂ)) :
    E.innerFun ξ ξ = 0 ↔ ξ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  let _ : MeasurableSpace E.Edge := borel E.Edge
  have _ : BorelSpace E.Edge := ⟨rfl⟩
  have _ : ∀ v, IsFiniteMeasureOnCompacts (E.fiberMeasure v) :=
    E.isFiniteMeasureOnCompacts_fiberMeasure
  by_contra hne
  have hex : ∃ e₀ : E.Edge, ξ e₀ ≠ 0 := by
    by_contra hzero
    push Not at hzero
    exact hne (CompactlySupportedContinuousMap.ext hzero)
  obtain ⟨e₀, he₀⟩ := hex
  let v := E.range e₀
  let g : E.Edge → ℝ := fun e ↦ Complex.normSq (ξ e)
  have hg_cont : Continuous g := Complex.continuous_normSq.comp ξ.continuous
  have hg_supp : HasCompactSupport g :=
    ξ.hasCompactSupport.comp_left (by simp [Complex.normSq_zero])
  have hg_int : Integrable g (E.fiberMeasure v) :=
    hg_cont.integrable_of_hasCompactSupport hg_supp
  have hnorm : (fun e ↦ star (ξ e) * ξ e) = fun e ↦ (g e : ℂ) := by
    ext e
    simpa [g, Complex.star_def, mul_comm] using Complex.mul_conj (ξ e)
  have hv0 : E.innerFun ξ ξ v = 0 := by
    have h0 := DFunLike.congr_fun h v
    simpa using h0
  rw [innerFun_apply, edgeIntegral, hnorm] at hv0
  have hint0 : ((@MeasureTheory.integral E.Edge ℝ _ _ (borel E.Edge)
      (E.fiberMeasure v) g : ℝ) : ℂ) = 0 :=
    (integral_ofReal (𝕜 := ℂ) (f := g)).symm.trans hv0
  have hre0 : @MeasureTheory.integral E.Edge ℝ _ _ (borel E.Edge) (E.fiberMeasure v) g = 0 :=
    Complex.ofReal_eq_zero.mp hint0
  have hae : g =ᵐ[E.fiberMeasure v] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg
      (fun e ↦ Complex.normSq_nonneg (ξ e)) hg_int).mp hre0
  let U : Set E.Edge := {e | 0 < g e}
  have hU_open : IsOpen U := isOpen_lt continuous_const hg_cont
  have he₀U : e₀ ∈ U := Complex.normSq_pos.mpr he₀
  have he₀_supp : e₀ ∈ (E.fiberMeasure v).support := by
    rw [E.support_fiberMeasure v]
    rfl
  have hpos : 0 < E.fiberMeasure v U :=
    (MeasureTheory.Measure.mem_support_iff_forall e₀).mp he₀_supp U (hU_open.mem_nhds he₀U)
  have hnull : E.fiberMeasure v U = 0 := by
    have hsub : U ⊆ {e | g e ≠ 0} := fun e he ↦ ne_of_gt he
    exact measure_mono_null hsub hae
  exact hpos.ne' hnull

end Integral

section VertexSets

variable (E : TopologicalQuiver.{u})

/-- The set of sinks $E^0_{\mathrm{sink}} = E^0 \setminus \overline{s(E^1)}$. -/
@[expose]
def sinkSet : Set E.Vertex :=
  (closure (Set.range E.source))ᶜ

/-- The set of finite receivers $E^0_{\mathrm{fin}}$: vertices admitting a precompact open
neighborhood `V` with `s⁻¹(closure V)` compact and `r` a local homeomorphism at every edge in
`s⁻¹(V)`. -/
@[expose]
def finSet : Set E.Vertex :=
  {v | ∃ V : Set E.Vertex, IsOpen V ∧ v ∈ V ∧ IsCompact (closure V) ∧
    IsCompact (E.source ⁻¹' closure V) ∧
    ∀ e ∈ E.source ⁻¹' V, IsLocalHomeomorphAt E.range e}

/-- The set of regular vertices $E^0_{\mathrm{reg}} = E^0_{\mathrm{fin}} \setminus
\overline{E^0_{\mathrm{sink}}}$. -/
@[expose]
def regSet : Set E.Vertex :=
  E.finSet \ closure E.sinkSet

/-- The set of singular vertices $E^0_{\mathrm{sing}} = E^0 \setminus E^0_{\mathrm{reg}}$. -/
@[expose]
def singSet : Set E.Vertex :=
  E.regSetᶜ

@[simp, grind =]
theorem mem_sinkSet_iff (v : E.Vertex) :
    v ∈ E.sinkSet ↔ v ∉ closure (Set.range E.source) :=
  Iff.rfl

theorem mem_finSet_iff (v : E.Vertex) :
    v ∈ E.finSet ↔
      ∃ V : Set E.Vertex, IsOpen V ∧ v ∈ V ∧ IsCompact (closure V) ∧
        IsCompact (E.source ⁻¹' closure V) ∧
        ∀ e ∈ E.source ⁻¹' V, IsLocalHomeomorphAt E.range e :=
  Iff.rfl

@[grind =]
theorem mem_regSet_iff (v : E.Vertex) :
    v ∈ E.regSet ↔ v ∈ E.finSet ∧ v ∉ closure E.sinkSet :=
  Iff.rfl

@[grind =]
theorem mem_singSet_iff (v : E.Vertex) :
    v ∈ E.singSet ↔ v ∉ E.regSet :=
  Iff.rfl

/-- Because `E.range` is continuous and an open map, `E.range` is a local homeomorphism at `e`
if and only if `E.range` is injective on some open neighborhood of `e`. -/
theorem isLocalHomeomorphAt_range_iff_exists_injOn (e : E.Edge) :
    IsLocalHomeomorphAt E.range e ↔
      ∃ U : Set E.Edge, IsOpen U ∧ e ∈ U ∧ Set.InjOn E.range U := by
  constructor
  · intro h
    obtain ⟨φ, heφ, hEq⟩ := h e rfl
    exact ⟨φ.source, φ.open_source, heφ, hEq ▸ φ.injOn⟩
  · rintro ⟨U, hU_open, heU, hInj⟩
    rw [IsLocalHomeomorphAt, isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    refine ⟨U, hU_open.mem_nhds heU,
      Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
        (E.continuous_range.comp continuous_subtype_val) (Set.injOn_iff_injective.mp hInj) ?_⟩
    intro W hW
    have hW_open : IsOpen (Subtype.val '' W) := hU_open.isOpenMap_subtype_val W hW
    have himg : U.domRestrict E.range '' W = E.range '' (Subtype.val '' W) := by
      ext y
      simp [Set.domRestrict_apply]
    rw [himg]
    exact E.isOpenMap_range _ hW_open

/-- Characterization of `finSet` in terms of `IsLocalHomeomorph` on the restricted map
`E.source ⁻¹' V → E.Vertex`. -/
theorem mem_finSet_iff_isLocalHomeomorph_restrict (v : E.Vertex) :
    v ∈ E.finSet ↔ ∃ V : Set E.Vertex, IsOpen V ∧ v ∈ V ∧ IsCompact (closure V) ∧
      IsCompact (E.source ⁻¹' closure V) ∧
      IsLocalHomeomorph (fun e : E.source ⁻¹' V ↦ E.range e.1) := by
  constructor
  · rintro ⟨V, hV_open, hvV, hK_V, hK_sV, hloc⟩
    refine ⟨V, hV_open, hvV, hK_V, hK_sV, ?_⟩
    rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
    intro ⟨e, he⟩
    obtain ⟨U, hU_open, heU, hInj⟩ := (E.isLocalHomeomorphAt_range_iff_exists_injOn e).mp
      (hloc e he)
    let W : Set (E.source ⁻¹' V) := Subtype.val ⁻¹' U
    have hW_open : IsOpen W := hU_open.preimage continuous_subtype_val
    have hsV_open : IsOpen (E.source ⁻¹' V) := hV_open.preimage E.continuous_source
    refine ⟨W, hW_open.mem_nhds heU,
      Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
        ((E.continuous_range.comp continuous_subtype_val).comp continuous_subtype_val) ?_ ?_⟩
    · intro ⟨a, ha⟩ ⟨b, hb⟩ hab
      exact Subtype.ext (Subtype.ext (hInj ha hb hab))
    · intro S hS
      have hS1 : IsOpen (Subtype.val '' S) := hW_open.isOpenMap_subtype_val S hS
      have hS2 : IsOpen (Subtype.val '' (Subtype.val '' S)) :=
        hsV_open.isOpenMap_subtype_val _ hS1
      have himg : (W.domRestrict fun e : E.source ⁻¹' V ↦ E.range e.1) '' S =
          E.range '' (Subtype.val '' (Subtype.val '' S)) := by
        ext y
        simp [Set.domRestrict_apply]
      rw [himg]
      exact E.isOpenMap_range _ hS2
  · rintro ⟨V, hV_open, hvV, hK_V, hK_sV, hloc⟩
    refine ⟨V, hV_open, hvV, hK_V, hK_sV, fun e he ↦ ?_⟩
    rw [E.isLocalHomeomorphAt_range_iff_exists_injOn]
    obtain ⟨W, hW_nhds, hEmb⟩ :=
      isLocalHomeomorph_iff_isOpenEmbedding_restrict.mp hloc ⟨e, he⟩
    have hsV_open : IsOpen (E.source ⁻¹' V) := hV_open.preimage E.continuous_source
    refine ⟨Subtype.val '' interior W,
      hsV_open.isOpenMap_subtype_val _ isOpen_interior,
      ⟨⟨e, he⟩, mem_interior_iff_mem_nhds.mpr hW_nhds, rfl⟩, ?_⟩
    rintro x ⟨⟨x', hx'⟩, hx'int, rfl⟩ y ⟨⟨y', hy'⟩, hy'int, rfl⟩ hxy
    have h1 := hEmb.injective (a₁ := ⟨⟨x', hx'⟩, interior_subset hx'int⟩)
      (a₂ := ⟨⟨y', hy'⟩, interior_subset hy'int⟩) hxy
    exact congrArg (fun z ↦ z.1.1) h1

/-- The sink set `E.sinkSet` is open in `E.Vertex`. -/
theorem isOpen_sinkSet : IsOpen E.sinkSet :=
  isClosed_closure.isOpen_compl

/-- The finite-receiver set `E.finSet` is open in `E.Vertex`. -/
theorem isOpen_finSet : IsOpen E.finSet := by
  refine isOpen_iff_forall_mem_open.mpr fun v ⟨V, hV_open, hvV, hK_V, hK_sV, hloc⟩ ↦ ?_
  exact ⟨V, fun w hw ↦ ⟨V, hV_open, hw, hK_V, hK_sV, hloc⟩, hV_open, hvV⟩

/-- The regular vertex set `E.regSet` is open in `E.Vertex`. -/
theorem isOpen_regSet : IsOpen E.regSet :=
  E.isOpen_finSet.sdiff isClosed_closure

/-- The singular vertex set `E.singSet` is closed in `E.Vertex`. -/
theorem isClosed_singSet : IsClosed E.singSet :=
  E.isOpen_regSet.isClosed_compl

/-- Every regular vertex is a finite receiver. -/
theorem regSet_subset_finSet : E.regSet ⊆ E.finSet :=
  Set.sdiff_subset

/-- Regular vertices and sinks are disjoint. -/
theorem disjoint_regSet_sinkSet : Disjoint E.regSet E.sinkSet :=
  Set.disjoint_sdiff_left.mono_right subset_closure

/-- Every regular vertex has a nonempty source fiber. -/
theorem source_preimage_nonempty_of_mem_regSet {v : E.Vertex} (hv : v ∈ E.regSet) :
    (E.source ⁻¹' {v}).Nonempty := by
  obtain ⟨⟨V, hV_open, hvV, _, hK_sV, _⟩, hv_ncl⟩ := hv
  have hv_nsink : v ∉ E.sinkSet := fun h ↦ hv_ncl (subset_closure h)
  have hv_cl : v ∈ closure (Set.range E.source) := by
    simpa [sinkSet] using hv_nsink
  let K : Set E.Edge := E.source ⁻¹' closure V
  have himg_closed : IsClosed (E.source '' K) :=
    (hK_sV.image E.continuous_source).isClosed
  have hv_cl_img : v ∈ closure (E.source '' K) := by
    rw [mem_closure_iff]
    intro W hW_open hvW
    have hWV : IsOpen (W ∩ V) := hW_open.inter hV_open
    have hvWV : v ∈ W ∩ V := ⟨hvW, hvV⟩
    obtain ⟨w, hwWV, e, rfl⟩ := (mem_closure_iff.mp hv_cl) (W ∩ V) hWV hvWV
    exact ⟨E.source e, hwWV.1, e, subset_closure hwWV.2, rfl⟩
  rw [himg_closed.closure_eq] at hv_cl_img
  obtain ⟨e, _, hev⟩ := hv_cl_img
  exact ⟨e, hev⟩

end VertexSets

section Category

/-- A morphism of topological quivers `E → F` consists of continuous maps on edges and vertices
commuting with the source and range maps. -/
@[ext]
structure Hom (E F : TopologicalQuiver.{u}) : Type u where
  /-- Underlying continuous map on edge spaces. -/
  mapEdge : E.Edge → F.Edge
  /-- Underlying continuous map on vertex spaces. -/
  mapVertex : E.Vertex → F.Vertex
  /-- Continuity of `mapEdge`. -/
  continuous_mapEdge : Continuous mapEdge
  /-- Continuity of `mapVertex`. -/
  continuous_mapVertex : Continuous mapVertex
  /-- Compatibility with source maps: `F.source ∘ mapEdge = mapVertex ∘ E.source`. -/
  source_comp : ∀ e, F.source (mapEdge e) = mapVertex (E.source e)
  /-- Compatibility with range maps: `F.range ∘ mapEdge = mapVertex ∘ E.range`. -/
  range_comp : ∀ e, F.range (mapEdge e) = mapVertex (E.range e)

namespace Hom

/-- The identity morphism on a topological quiver `E`. -/
@[expose, simps]
def id (E : TopologicalQuiver.{u}) : Hom E E where
  mapEdge := _root_.id
  mapVertex := _root_.id
  continuous_mapEdge := continuous_id
  continuous_mapVertex := continuous_id
  source_comp _ := rfl
  range_comp _ := rfl

/-- Composition of topological quiver morphisms `f : Hom E F` and `g : Hom F G`. -/
@[expose, simps]
def comp {E F G : TopologicalQuiver.{u}} (f : Hom E F) (g : Hom F G) : Hom E G where
  mapEdge := g.mapEdge ∘ f.mapEdge
  mapVertex := g.mapVertex ∘ f.mapVertex
  continuous_mapEdge := g.continuous_mapEdge.comp f.continuous_mapEdge
  continuous_mapVertex := g.continuous_mapVertex.comp f.continuous_mapVertex
  source_comp e := by simp [f.source_comp, g.source_comp]
  range_comp e := by simp [f.range_comp, g.range_comp]

end Hom

/-- Category structure $\mathbf{Q}$ on topological quivers and quiver morphisms. -/
instance instCategory : CategoryTheory.Category TopologicalQuiver.{u} where
  Hom := Hom
  id := Hom.id
  comp := @Hom.comp
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[simp]
theorem id_mapEdge (E : TopologicalQuiver.{u}) : (𝟙 E : Hom E E).mapEdge = _root_.id :=
  rfl

@[simp]
theorem id_mapVertex (E : TopologicalQuiver.{u}) : (𝟙 E : Hom E E).mapVertex = _root_.id :=
  rfl

@[simp]
theorem comp_mapEdge {E F G : TopologicalQuiver.{u}} (f : E ⟶ F) (g : F ⟶ G) :
    (f ≫ g).mapEdge = g.mapEdge ∘ f.mapEdge :=
  rfl

@[simp]
theorem comp_mapVertex {E F G : TopologicalQuiver.{u}} (f : E ⟶ F) (g : F ⟶ G) :
    (f ≫ g).mapVertex = g.mapVertex ∘ f.mapVertex :=
  rfl

end Category

section Helpers

/-- Any function `g ∈ C₀(X, ℂ)` on a locally compact Hausdorff space can be uniformly
approximated within `ε > 0` by a compactly supported continuous function `ζ ∈ C_c(X, ℂ)` whose
topological support is contained in `{x | g x ≠ 0}`. -/
theorem exists_compactlySupported_norm_sub_lt {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] (g : C₀(X, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ζ : C_c(X, ℂ),
      ‖g - (ζ : C₀(X, ℂ))‖ ≤ ε ∧ tsupport ζ ⊆ {x | g x ≠ 0} := by
  let K : Set X := {x | ε ≤ ‖g x‖}
  have hK_closed : IsClosed K :=
    isClosed_le continuous_const (continuous_norm.comp g.continuous)
  have hmem_cocomp : {x | ‖g x‖ < ε} ∈ Filter.cocompact X := by
    have hlt : ∀ᶠ x in Filter.cocompact X, ‖g x‖ < ε := by
      simpa [Real.dist_eq, dist_zero_right] using
        Metric.tendsto_nhds.mp (zero_at_infty g) ε hε
    exact Filter.eventually_iff.mp hlt
  obtain ⟨C, hC_comp, hCK⟩ := Filter.mem_cocompact.mp hmem_cocomp
  have hK_sub_C : K ⊆ C := by
    intro x hx
    by_contra hxC
    have hlt : ‖g x‖ < ε := hCK hxC
    exact not_lt_of_ge hx hlt
  have hK_comp : IsCompact K := hC_comp.of_isClosed_subset hK_closed hK_sub_C
  let V : Set X := {x | g x ≠ 0}
  have hV_open : IsOpen V :=
    (isClosed_singleton (x := (0 : ℂ))).preimage g.continuous |>.isOpen_compl
  have hKV : K ⊆ V := fun x hx hgx ↦ by
    have : ε ≤ 0 := by simpa [K, hgx] using hx
    exact hε.not_ge this
  obtain ⟨χ, hχ_eq, hχ_comp, hχ_supp, hχ_Icc⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK_comp hV_open hKV
  let ζfun : X → ℂ := fun x ↦ (χ x : ℂ) * g x
  have hζ_cont : Continuous ζfun :=
    (Complex.continuous_ofReal.comp χ.continuous).mul g.continuous
  have hζ_tsupp : tsupport ζfun ⊆ tsupport χ := by
    refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport χ)
    have hx' : (χ x : ℂ) * g x ≠ 0 := hx
    exact subset_tsupport _ (Complex.ofReal_ne_zero.mp (mul_ne_zero_iff.mp hx').1)
  have hζ_comp : HasCompactSupport ζfun :=
    hχ_comp.of_isClosed_subset (isClosed_tsupport ζfun) hζ_tsupp
  let ζ : C_c(X, ℂ) := ⟨⟨ζfun, hζ_cont⟩, hζ_comp⟩
  refine ⟨ζ, ?_, hζ_tsupp.trans hχ_supp⟩
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
    BoundedContinuousFunction.norm_le hε.le]
  intro x
  have hdiff : (g - (ζ : C₀(X, ℂ))).toBCF x = ((1 - χ x : ℝ) : ℂ) * g x := by
    change g x - ζfun x = _
    simp only [ζfun]
    push_cast
    ring
  rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (hχ_Icc x).2)]
  by_cases hxK : x ∈ K
  · simp [hχ_eq hxK, hε.le]
  · have hlt : ‖g x‖ < ε := lt_of_not_ge hxK
    have hle1 : 1 - χ x ≤ 1 := sub_le_self 1 (hχ_Icc x).1
    calc
      (1 - χ x) * ‖g x‖ ≤ 1 * ‖g x‖ := mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)
      _ = ‖g x‖ := one_mul _
      _ ≤ ε := hlt.le

/-- Finite compactly supported partition of unity subordinate to a finite open cover of a compact
subset of a locally compact Hausdorff space. -/
theorem exists_compactlySupported_partitionOfUnity {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] {K : Set X} (hK : IsCompact K) {m : ℕ} (U : Fin m → Set X)
    (hU : ∀ i, IsOpen (U i)) (hKU : K ⊆ ⋃ i, U i) :
    ∃ χ : Fin m → C_c(X, ℝ), (∀ i x, 0 ≤ χ i x) ∧ (∀ i, tsupport (χ i) ⊆ U i) ∧
      (∀ x, ∑ i, χ i x ≤ 1) ∧ (∀ x ∈ K, ∑ i, χ i x = 1) := by
  obtain ⟨f, hf_sub, hf_comp⟩ :=
    PartitionOfUnity.exists_isSubordinate_of_locallyFinite_t2space hK U hU
      (locallyFinite_of_finite U) hKU
  refine ⟨fun i ↦ ⟨f i, hf_comp i⟩, fun i x ↦ f.nonneg i x, fun i ↦ hf_sub i,
    fun x ↦ ?_, fun x hx ↦ ?_⟩
  · simpa [finsum_eq_sum_of_fintype] using f.sum_le_one x
  · simpa [finsum_eq_sum_of_fintype] using f.sum_eq_one hx

end Helpers

section FiberAtoms

variable (E : TopologicalQuiver.{u})

/-- On an open set `U` where `E.range` is injective, the fiber measure `E.fiberMeasure (E.range e)`
gives strictly positive measure to `{e}`. -/
theorem fiberMeasure_singleton_pos {U : Set E.Edge} (hU : IsOpen U) (hInj : Set.InjOn E.range U)
    {e : E.Edge} (he : e ∈ U) : 0 < E.fiberMeasure (E.range e) {e} := by
  let _ : MeasurableSpace E.Edge := borel E.Edge
  have he_supp : e ∈ (E.fiberMeasure (E.range e)).support := by
    rw [E.support_fiberMeasure]
    rfl
  have hU_pos : 0 < E.fiberMeasure (E.range e) U :=
    (MeasureTheory.Measure.mem_support_iff_forall e).mp he_supp U (hU.mem_nhds he)
  have hcompl : U \ {e} ⊆ (E.range ⁻¹' {E.range e})ᶜ := by
    intro x ⟨hxU, hxe⟩ hrx
    exact hxe (hInj hxU he hrx)
  have hnull : E.fiberMeasure (E.range e) (U \ {e}) = 0 :=
    measure_mono_null hcompl (E.fiberMeasure_compl_range_preimage (E.range e))
  have hsub : U ⊆ {e} ∪ (U \ {e}) := fun x hx ↦ by
    by_cases hxe : x = e
    · exact Or.inl hxe
    · exact Or.inr ⟨hx, hxe⟩
  calc
    0 < E.fiberMeasure (E.range e) U := hU_pos
    _ ≤ E.fiberMeasure (E.range e) ({e} ∪ (U \ {e})) := measure_mono hsub
    _ ≤ E.fiberMeasure (E.range e) {e} + E.fiberMeasure (E.range e) (U \ {e}) :=
      measure_union_le _ _
    _ = E.fiberMeasure (E.range e) {e} := by simp [hnull]

/-- Every singleton `{e}` has finite measure under `E.fiberMeasure (E.range e)`. -/
theorem fiberMeasure_singleton_lt_top (e : E.Edge) :
    E.fiberMeasure (E.range e) {e} < ⊤ := by
  let _ : MeasurableSpace E.Edge := borel E.Edge
  have _ : IsFiniteMeasureOnCompacts (E.fiberMeasure (E.range e)) :=
    E.isFiniteMeasureOnCompacts_fiberMeasure (E.range e)
  exact isCompact_singleton.measure_lt_top

/-- If `f : E.Edge → ℂ` vanishes outside a set `U` on which `E.range` is injective and
`e ∈ U`, then the fiber integral at `E.range e` collapses to the singleton atom formula. -/
theorem edgeIntegral_eq_atom_mul {U : Set E.Edge} (hInj : Set.InjOn E.range U)
    {f : E.Edge → ℂ} (hf : ∀ x ∉ U, f x = 0) {e : E.Edge} (he : e ∈ U) :
    E.edgeIntegral (E.range e) f =
      ((E.fiberMeasure (E.range e) {e}).toReal : ℂ) * f e := by
  let _ : MeasurableSpace E.Edge := borel E.Edge
  have _ : BorelSpace E.Edge := ⟨rfl⟩
  have hae : ∀ᵐ x ∂(E.fiberMeasure (E.range e)), x ∈ E.range ⁻¹' {E.range e} := by
    rw [ae_iff]
    exact E.fiberMeasure_compl_range_preimage (E.range e)
  have hcongr : f =ᵐ[E.fiberMeasure (E.range e)] Set.indicator {e} (fun _ ↦ f e) := by
    filter_upwards [hae] with x hx
    by_cases hxe : x = e
    · simp [hxe]
    · have hxU : x ∉ U := fun hxU ↦ hxe (hInj hxU he hx)
      simp [hf x hxU, hxe]
  rw [edgeIntegral, MeasureTheory.integral_congr_ae hcongr,
    MeasureTheory.integral_indicator_const (f e) (MeasurableSet.singleton e),
    Measure.real_def, Complex.real_smul]

/-- On any open set `U` where `E.range` is injective, the atom weight
`e ↦ (E.fiberMeasure (E.range e) {e}).toReal` is continuous on `U`. -/
theorem continuousOn_fiberMeasure_singleton_toReal {U : Set E.Edge} (hU : IsOpen U)
    (hInj : Set.InjOn E.range U) :
    ContinuousOn (fun e ↦ (E.fiberMeasure (E.range e) {e}).toReal) U := by
  intro e₀ he₀
  obtain ⟨K, hK_nhds, hKU, hK_comp⟩ :=
    LocallyCompactSpace.local_compact_nhds e₀ U (hU.mem_nhds he₀)
  obtain ⟨χ, hχ_eq, hχ_comp, hχ_supp, _⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK_comp hU hKU
  let ξfun : E.Edge → ℂ := fun e ↦ (χ e : ℂ)
  have hξ_tsupp : tsupport ξfun ⊆ tsupport χ := by
    refine closure_minimal (fun e he ↦ ?_) (isClosed_tsupport χ)
    exact subset_tsupport _ (Complex.ofReal_ne_zero.mp he)
  let ξ : C_c(E.Edge, ℂ) :=
    ⟨⟨ξfun, Complex.continuous_ofReal.comp χ.continuous⟩,
      hχ_comp.of_isClosed_subset (isClosed_tsupport ξfun) hξ_tsupp⟩
  have hξ_zero : ∀ e ∉ U, ξ e = 0 := by
    intro e heU
    have he_supp : e ∉ tsupport χ := fun h ↦ heU (hχ_supp h)
    have hχ0 : χ e = 0 := image_eq_zero_of_notMem_tsupport he_supp
    change (χ e : ℂ) = 0
    simp [hχ0]
  have hcont_re : Continuous (fun e ↦ (E.edgeIntegral (E.range e) ξ).re) :=
    Complex.continuous_re.comp ((E.continuous_integral ξ).comp E.continuous_range)
  have heq : ∀ᶠ e in 𝓝[U] e₀,
      (E.edgeIntegral (E.range e) ξ).re = (E.fiberMeasure (E.range e) {e}).toReal := by
    filter_upwards [nhdsWithin_le_nhds hK_nhds, self_mem_nhdsWithin] with e heK heU
    rw [E.edgeIntegral_eq_atom_mul hInj hξ_zero heU]
    have hχ1 : ξ e = 1 := by
      change (χ e : ℂ) = 1
      simp [hχ_eq heK]
    simp [hχ1]
  refine (hcont_re.continuousAt.continuousWithinAt).congr_of_eventuallyEq
    (heq.mono fun _ h ↦ h.symm) ?_
  have heq0 := E.edgeIntegral_eq_atom_mul hInj hξ_zero he₀
  have hχ1 : ξ e₀ = 1 := by
    change (χ e₀ : ℂ) = 1
    simp [hχ_eq (mem_of_mem_nhds hK_nhds)]
  rw [hχ1, mul_one] at heq0
  rw [heq0, Complex.ofReal_re]

end FiberAtoms

section Witnesses

/-- Unit-loop topological quiver: one vertex `PUnit`, one edge `PUnit`, counting measure. -/
@[expose]
noncomputable def unitLoopQuiver : TopologicalQuiver.{0} where
  Vertex := PUnit
  Edge := PUnit
  source _ := PUnit.unit
  continuous_source := continuous_const
  range _ := PUnit.unit
  continuous_range := continuous_const
  isOpenMap_range := fun s _ ↦ by
    rcases Set.eq_empty_or_nonempty s with rfl | ⟨_, _⟩ <;> simp [isOpen_discrete]
  fiberMeasure _ := @MeasureTheory.Measure.count PUnit (borel PUnit)
  isFiniteMeasureOnCompacts_fiberMeasure _ := by
    let _ : MeasurableSpace PUnit := borel PUnit
    have _ : MeasurableSingletonClass PUnit := ⟨fun _ ↦ (isClosed_discrete _).measurableSet⟩
    infer_instance
  support_fiberMeasure _ := by
    let _ : MeasurableSpace PUnit := borel PUnit
    ext e
    have hsupp : e ∈ (@MeasureTheory.Measure.count PUnit (borel PUnit)).support := by
      rw [MeasureTheory.Measure.mem_support_iff_forall]
      intro U hU
      have heU : e ∈ U := mem_of_mem_nhds hU
      have hsub : {e} ⊆ U := Set.singleton_subset_iff.mpr heU
      calc
        0 < (1 : ENNReal) := zero_lt_one
        _ = @MeasureTheory.Measure.count PUnit (borel PUnit) {e} := by simp
        _ ≤ @MeasureTheory.Measure.count PUnit (borel PUnit) U := measure_mono hsub
    simp [hsupp]
  continuous_integral _ := continuous_of_discreteTopology
  hasCompactSupport_integral _ := HasCompactSupport.of_compactSpace _

/-- Every vertex of `unitLoopQuiver` is a regular vertex, so `sinkSet` is empty. -/
theorem sinkSet_unitLoopQuiver : unitLoopQuiver.sinkSet = ∅ := by
  ext (w : PUnit)
  change w ∈ (closure (Set.range (fun _ : PUnit ↦ PUnit.unit)))ᶜ ↔ w ∈ (∅ : Set PUnit)
  have hr : Set.range (fun _ : PUnit ↦ PUnit.unit) = Set.univ := by
    ext x; simp
  rw [hr, closure_univ]
  simp

/-- Every vertex of `unitLoopQuiver` belongs to `regSet`. -/
theorem regSet_unitLoopQuiver : unitLoopQuiver.regSet = Set.univ := by
  ext v
  refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  refine ⟨⟨Set.univ, isOpen_univ, trivial, ?_, ?_, fun e _ ↦ ?_⟩, ?_⟩
  · rw [closure_univ]
    exact (isCompact_univ : IsCompact (Set.univ : Set PUnit))
  · rw [closure_univ, Set.preimage_univ]
    exact (isCompact_univ : IsCompact (Set.univ : Set PUnit))
  · rw [unitLoopQuiver.isLocalHomeomorphAt_range_iff_exists_injOn]
    exact ⟨Set.univ, isOpen_univ, trivial, fun _ _ _ _ _ ↦ rfl⟩
  · simp [sinkSet_unitLoopQuiver]

/-- Isolated-vertex topological quiver: one vertex `PUnit`, no edges `PEmpty`, zero measure. -/
@[expose]
def isolatedVertexQuiver : TopologicalQuiver.{0} where
  Vertex := PUnit
  Edge := PEmpty
  source := PEmpty.elim
  continuous_source := continuous_of_discreteTopology
  range := PEmpty.elim
  continuous_range := continuous_of_discreteTopology
  isOpenMap_range := fun s _ ↦ by
    have : s = ∅ := Set.eq_empty_of_isEmpty s
    subst this
    simp
  fiberMeasure _ := 0
  isFiniteMeasureOnCompacts_fiberMeasure _ := by
    let _ : MeasurableSpace PEmpty.{1} := borel PEmpty.{1}
    infer_instance
  support_fiberMeasure _ := by
    let _ : MeasurableSpace PEmpty.{1} := borel PEmpty.{1}
    ext e
    exact PEmpty.elim e
  continuous_integral _ := continuous_of_discreteTopology
  hasCompactSupport_integral _ := HasCompactSupport.of_compactSpace _

/-- The vertex of `isolatedVertexQuiver` is a sink. -/
theorem sinkSet_isolatedVertexQuiver : isolatedVertexQuiver.sinkSet = Set.univ := by
  ext (v : PUnit)
  change v ∈ (closure (Set.range (PEmpty.elim : PEmpty → PUnit)))ᶜ ↔
    v ∈ (Set.univ : Set PUnit)
  have hr : Set.range (PEmpty.elim : PEmpty → PUnit) = ∅ := Set.range_eq_empty _
  rw [hr, closure_empty]
  simp

/-- `isolatedVertexQuiver` has no regular vertices. -/
theorem regSet_isolatedVertexQuiver : isolatedVertexQuiver.regSet = ∅ := by
  ext v
  simp [regSet, sinkSet_isolatedVertexQuiver]

/-- Two-vertex step quiver on `Bool`: one edge from `false` to `true` with Dirac measure at the
unique edge over `true` and zero measure over `false`, giving a `[Nontrivial]` vertex space with
`sinkSet = {true}` and `regSet = {false}`. -/
@[expose]
noncomputable def twoVertexQuiver : TopologicalQuiver.{0} where
  Vertex := Bool
  Edge := PUnit
  source _ := false
  continuous_source := continuous_const
  range _ := true
  continuous_range := continuous_const
  isOpenMap_range := fun s _ ↦ by
    rcases Set.eq_empty_or_nonempty s with rfl | ⟨_, _⟩ <;> simp [isOpen_discrete]
  fiberMeasure v :=
    if v then @MeasureTheory.Measure.dirac PUnit (borel PUnit) PUnit.unit else 0
  isFiniteMeasureOnCompacts_fiberMeasure v := by
    let _ : MeasurableSpace PUnit.{1} := borel PUnit.{1}
    cases v
    · simp only [Bool.false_eq_true, ↓reduceIte]; infer_instance
    · simp only [↓reduceIte]; infer_instance
  support_fiberMeasure v := by
    let _ : MeasurableSpace PUnit.{1} := borel PUnit.{1}
    cases v
    · ext e; simp
    · ext e
      simp only [Set.mem_preimage, Set.mem_singleton_iff, iff_true]
      rw [MeasureTheory.Measure.mem_support_iff_forall]
      intro U hU
      have hmem : PUnit.unit ∈ U := by simpa using mem_of_mem_nhds hU
      simp [MeasureTheory.Measure.dirac_apply_of_mem hmem]
  continuous_integral _ := continuous_of_discreteTopology
  hasCompactSupport_integral _ := HasCompactSupport.of_compactSpace _

/-- In `twoVertexQuiver`, `true` is the unique sink. -/
theorem sinkSet_twoVertexQuiver : twoVertexQuiver.sinkSet = {true} := by
  ext (v : Bool)
  change v ∈ (closure (Set.range (fun _ : PUnit ↦ false)))ᶜ ↔ v ∈ ({true} : Set Bool)
  rw [Set.range_const, (isClosed_discrete ({false} : Set Bool)).closure_eq]
  cases v <;> simp

/-- In `twoVertexQuiver`, `false` is the unique regular vertex. -/
theorem regSet_twoVertexQuiver : twoVertexQuiver.regSet = {false} := by
  let t : twoVertexQuiver.Vertex := true
  let f : twoVertexQuiver.Vertex := false
  have hs : twoVertexQuiver.sinkSet = {t} := sinkSet_twoVertexQuiver
  have hcl : closure twoVertexQuiver.sinkSet = {t} := by
    rw [hs, closure_singleton]
  ext v
  rw [regSet, Set.mem_sdiff, hcl]
  change (v ∈ twoVertexQuiver.finSet ∧ v ∉ ({t} : Set twoVertexQuiver.Vertex)) ↔
    v = f
  have hdisj : v = f ∨ v = t := Bool.dichotomy v
  rcases hdisj with rfl | rfl
  · have hft : f ≠ t := Bool.false_ne_true
    refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨⟨({t} : Set twoVertexQuiver.Vertex)ᶜ,
        isClosed_singleton.isOpen_compl, hft, ?_, ?_, fun e _ ↦ ?_⟩, hft⟩⟩
    · have hc : ({t} : Set twoVertexQuiver.Vertex)ᶜ = {f} := by
        ext w
        rcases Bool.dichotomy w with h | h <;> rw [h]
        · exact iff_of_true hft rfl
        · exact iff_of_false (not_not.mpr rfl) Bool.false_ne_true.symm
      rw [hc, closure_singleton]
      exact isCompact_singleton
    · have hpre : twoVertexQuiver.source ⁻¹' closure ({t} : Set twoVertexQuiver.Vertex)ᶜ =
          Set.univ := by
        ext e
        simp only [Set.mem_preimage, Set.mem_univ, iff_true]
        refine subset_closure ?_
        exact hft
      rw [hpre]
      exact (isCompact_univ : IsCompact (Set.univ : Set PUnit))
    · rw [twoVertexQuiver.isLocalHomeomorphAt_range_iff_exists_injOn]
      exact ⟨Set.univ, isOpen_univ, trivial, fun _ _ _ _ _ ↦ rfl⟩
  · have htf : t ≠ f := Bool.false_ne_true.symm
    simp [htf]

end Witnesses

end TopologicalQuiver

end PaperLib
