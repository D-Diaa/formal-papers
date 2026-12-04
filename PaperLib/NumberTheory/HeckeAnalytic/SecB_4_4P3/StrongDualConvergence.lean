module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import Mathlib.Topology.UniformSpace.Equicontinuity
public import TauCeti.Analysis.LocallyConvex.FinalTopology

import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Strong-dual convergence on barrelled semi-Montel and LF-spaces

This module develops the locally convex inductive-limit, barrelledness, semi-Montel, completeness,
and Banach–Steinhaus strong-dual convergence infrastructure over real and complex scalars
(`RCLike 𝕜`), built directly on `TauCeti.finalLocallyConvexTopology` and Mathlib's
`BarrelledSpace` and `StrongDual`.

## Main declarations

### Final locally convex topologies over `RCLike`
* `NumberTheory.HeckeAnalytic.finalLocallyConvexTopology_continuousSMul`: scalar multiplication by
  `𝕜` is continuous for the final locally convex topology when each generating space has continuous
  constant scalar multiplication by `𝕜`.
* `NumberTheory.HeckeAnalytic.finalLocallyConvexTopology_locallyConvexSpace`: the final locally
  convex topology is locally convex over `𝕜` (with the `ComplexOrder` partial order).
* `NumberTheory.HeckeAnalytic.finalLocallyConvexTopology_polynormableSpace`: the final locally
  convex topology is polynormable over `𝕜`.
* `NumberTheory.HeckeAnalytic.finalLocallyConvexTopology_continuous_seminorm_iff`: a `𝕜`-seminorm
  is continuous for the final locally convex topology if and only if its pullbacks to all
  generating spaces are continuous.
* `NumberTheory.HeckeAnalytic.finalLocallyConvexTopology_continuous_seminorm_iff_real`: real
  version of the continuous-seminorm criterion.

### Barrelledness of final locally convex topologies
* `NumberTheory.HeckeAnalytic.barrelledSpace_finalLocallyConvexTopology`: the final locally convex
  topology induced by linear maps from barrelled spaces is barrelled.
* `NumberTheory.HeckeAnalytic.barrelledSpace_finalLocallyConvexTopology_real`: real version of
  barrelledness of final locally convex topologies.

### Semi-Montel spaces
* `NumberTheory.HeckeAnalytic.SemiMontelSpace`: topological vector spaces in which the closure of
  every von Neumann bounded set is compact.
* `NumberTheory.HeckeAnalytic.isCompact_of_isClosed_of_isVonNBounded`: every closed von Neumann
  bounded subset of a semi-Montel space is compact.
* `NumberTheory.HeckeAnalytic.isVonNBounded_rclike_iff_real`: von Neumann boundedness over `𝕜`
  agrees with von Neumann boundedness over `ℝ`.
* `NumberTheory.HeckeAnalytic.SemiMontelSpace.of_real`: transferring `SemiMontelSpace` from `ℝ`
  to `𝕜`.
* `NumberTheory.HeckeAnalytic.SemiMontelSpace.to_real`: transferring `SemiMontelSpace` from `𝕜`
  to `ℝ`.
* `NumberTheory.HeckeAnalytic.SemiMontelSpace.of_isCompact_closed`: constructing `SemiMontelSpace`
  from compactness of closed bounded subsets in a `T1Space` regular space.
* `NumberTheory.HeckeAnalytic.instSemiMontelSpaceOfProperSpace`: proper normed spaces are
  semi-Montel.
* `NumberTheory.HeckeAnalytic.instSemiMontelSpaceOfFiniteDimensional`: finite-dimensional normed
  spaces over `RCLike 𝕜` are semi-Montel.

### Banach–Steinhaus and semi-Montel strong-dual convergence
* `NumberTheory.HeckeAnalytic.tendstoUniformlyOn_isCompact_of_uniformEquicontinuous`: a pointwise
  convergent filter of continuous linear maps that is uniformly equicontinuous on a member of the
  filter converges uniformly on every compact set to a continuous linear map.
* `NumberTheory.HeckeAnalytic.tendsto_strongDual_of_tendsto_pointwise`: on a barrelled semi-Montel
  space, a pointwise convergent filter of continuous linear functionals that is pointwise bounded
  on a member of the filter converges in `StrongDual 𝕜 E`.
* `NumberTheory.HeckeAnalytic.tendsto_strongDual_seq_of_tendsto_pointwise`: sequential version
  requiring only pointwise convergence.
* `NumberTheory.HeckeAnalytic.hasSum_strongDual_of_summable_norm_pointwise`: on a barrelled
  semi-Montel space, any family of functionals with pointwise summable norms is unconditionally
  summable in `StrongDual 𝕜 E`, with evaluation commuting with the sum.
* `NumberTheory.HeckeAnalytic.strongDual_tsum_eq_of_pointwise_eq`: two pointwise norm-summable
  families in `StrongDual 𝕜 E` with the same pointwise sums have equal `tsum` in `StrongDual 𝕜 E`.

### Regularity, strictness, completeness, and semi-Montel transfer for countable LF-spaces
* `NumberTheory.HeckeAnalytic.exists_subset_range_of_isVonNBounded_of_seminorm_sep`: diagonal
  seminorm separation criterion ensuring that a bounded set in a countable inductive limit lies in
  a single step.
* `NumberTheory.HeckeAnalytic.isEmbedding_of_continuous_comp_eq`: a continuous linear map whose
  composition with a continuous linear map is a topological embedding is itself a topological
  embedding.
* `NumberTheory.HeckeAnalytic.isEmbedding_of_continuous_retraction`: a continuous linear map with
  a continuous linear left inverse is a topological embedding.
* `NumberTheory.HeckeAnalytic.isVonNBounded_preimage_of_continuous_retraction`: the preimage of a
  bounded set under a continuous linear map admitting a continuous linear retraction is bounded.
* `NumberTheory.HeckeAnalytic.exists_isVonNBounded_image_eq_of_continuous_retraction`: a bounded
  subset contained in the range of a retracted continuous linear map is the image of a bounded
  subset of the domain.
* `NumberTheory.HeckeAnalytic.semiMontelSpace_finalLocallyConvexTopology`: a Hausdorff regular
  final locally convex topology generated by semi-Montel spaces is semi-Montel.
* `NumberTheory.HeckeAnalytic.completeSpace_finalLocallyConvexTopology`: completeness of a strict
  countable locally convex inductive limit of complete locally convex spaces (Schaefer II.6.6).
* `NumberTheory.HeckeAnalytic.completeSpace_finalLocallyConvexTopology_rclike`: `RCLike` wrapper
  for `completeSpace_finalLocallyConvexTopology`.

### Concrete witnesses
* `NumberTheory.HeckeAnalytic.euclideanSpace_fin2_barrelledSpace`
* `NumberTheory.HeckeAnalytic.euclideanSpace_fin2_semiMontelSpace`
* `NumberTheory.HeckeAnalytic.euclideanSpace_fin2_geometric_strongDual_hasSum`

## References

* H. H. Schaefer, *Topological Vector Spaces*, Chapter II, §6.6 and §7.2, Corollary 1.
* F. Trèves, *Topological Vector Spaces, Distributions and Kernels*, Chapter 34.
-/

public section

noncomputable section

open Bornology Filter Set Topology
open scoped NNReal Pointwise Uniformity

namespace NumberTheory.HeckeAnalytic

/-! ### 1. Final locally convex topology extensions over `RCLike` -/

section FinalLocallyConvex

variable {ι 𝕜 : Type*} [RCLike 𝕜] {E : ι → Type*} {F : Type*}
  [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)] [∀ i, Module ℝ (E i)]
  [∀ i, IsScalarTower ℝ 𝕜 (E i)] [∀ i, TopologicalSpace (E i)]
  [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]

/-- Scalar multiplication by `𝕜` is continuous for the final locally convex topology generated by
a family of `𝕜`-linear maps from spaces with continuous constant `𝕜`-scalar multiplication. -/
theorem finalLocallyConvexTopology_continuousSMul
    [∀ i, ContinuousConstSMul 𝕜 (E i)] (f : ∀ i, E i →ₗ[𝕜] F) :
    @ContinuousSMul 𝕜 F _ _
      (TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ) := by
  let _ : TopologicalSpace F :=
    TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ
  let mulI : F →ₗ[ℝ] F :=
    { toFun := fun x ↦ (RCLike.I : 𝕜) • x
      map_add' := fun x y ↦ smul_add _ x y
      map_smul' := fun r x ↦ by
        simp only [RingHom.id_apply]
        rw [← algebraMap_smul 𝕜 r, ← algebraMap_smul 𝕜 r, smul_smul, smul_smul,
          Algebra.commutes] }
  have hmulI : Continuous mulI := by
    refine (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
      (fun i ↦ (f i).restrictScalars ℝ) mulI).2 fun i ↦ ?_
    have hcomp : (mulI : F → F) ∘ (f i).restrictScalars ℝ =
        (f i) ∘ fun x : E i ↦ (RCLike.I : 𝕜) • x := by
      ext x
      simp [mulI]
    rw [hcomp]
    exact (TauCeti.FinalLocallyConvexTopology.continuous
      (fun j ↦ (f j).restrictScalars ℝ) i).comp (continuous_const_smul (RCLike.I : 𝕜))
  refine ⟨?_⟩
  have hsmul : (fun p : 𝕜 × F ↦ p.1 • p.2) =
      fun p : 𝕜 × F ↦ (RCLike.re p.1) • p.2 + (RCLike.im p.1) • mulI p.2 := by
    ext ⟨c, x⟩
    change c • x = (RCLike.re c) • x + (RCLike.im c) • ((RCLike.I : 𝕜) • x)
    rw [← algebraMap_smul 𝕜 (RCLike.re c), ← algebraMap_smul 𝕜 (RCLike.im c), smul_smul,
      ← add_smul]
    simp only [RCLike.algebraMap_eq_ofReal, RCLike.re_add_im]
  rw [hsmul]
  exact ((RCLike.continuous_re.comp continuous_fst).smul continuous_snd).add
    ((RCLike.continuous_im.comp continuous_fst).smul (hmulI.comp continuous_snd))

section LocallyConvexRCLike

open scoped ComplexOrder

/-- The final locally convex topology generated by `𝕜`-linear maps is a locally convex space over
`𝕜` (with the `ComplexOrder` partial order). -/
theorem finalLocallyConvexTopology_locallyConvexSpace (f : ∀ i, E i →ₗ[𝕜] F) :
    @LocallyConvexSpace 𝕜 F _ _ _ _
      (TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ) := by
  let _ : TopologicalSpace F :=
    TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ
  refine LocallyConvexSpace.ofBases 𝕜 F (fun _ s ↦ s)
    (fun x s ↦ s ∈ 𝓝 x ∧ Convex ℝ s)
    (fun x ↦ LocallyConvexSpace.convex_basis (𝕜 := ℝ) x) fun _ _ hs ↦ ?_
  exact convex_of_nonneg_surjective_algebraMap 𝕜
    (fun _ ↦ RCLike.nonneg_iff_exists_ofReal.mp) hs.2

end LocallyConvexRCLike

/-- The final locally convex topology generated by `𝕜`-linear maps from spaces with continuous
constant `𝕜`-scalar multiplication is polynormable over `𝕜`. -/
theorem finalLocallyConvexTopology_polynormableSpace
    [∀ i, ContinuousConstSMul 𝕜 (E i)] (f : ∀ i, E i →ₗ[𝕜] F) :
    @PolynormableSpace 𝕜 F _ _ _
      (TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ) := by
  open scoped ComplexOrder in
  let _ : TopologicalSpace F :=
    TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ
  have _ : ContinuousSMul 𝕜 F := finalLocallyConvexTopology_continuousSMul f
  have _ : LocallyConvexSpace 𝕜 F := finalLocallyConvexTopology_locallyConvexSpace f
  exact LocallyConvexSpace.toPolynormableSpace

/-- A `𝕜`-seminorm on `F` is continuous for the final locally convex topology generated by
`𝕜`-linear maps from topological additive groups if and only if its pullback along every
generating map is continuous. -/
theorem finalLocallyConvexTopology_continuous_seminorm_iff
    [∀ i, IsTopologicalAddGroup (E i)] (f : ∀ i, E i →ₗ[𝕜] F) (q : Seminorm 𝕜 F) :
    @Continuous F ℝ
        (TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ) _ q ↔
      ∀ i, Continuous (q.comp (f i)) := by
  let tF : TopologicalSpace F :=
    TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ
  constructor
  · intro hq i
    exact hq.comp
      (TauCeti.FinalLocallyConvexTopology.continuous (fun j ↦ (f j).restrictScalars ℝ) i)
  · intro hq
    let p : SeminormFamily 𝕜 F Unit := fun _ ↦ q
    let tq : TopologicalSpace F := p.moduleFilterBasis.topology
    have hp : @WithSeminorms 𝕜 F Unit _ _ _ p tq := ⟨rfl⟩
    have _ : @IsTopologicalAddGroup F tq _ := hp.isTopologicalAddGroup
    have hsmulK : @ContinuousSMul 𝕜 F _ _ tq := hp.continuousSMul
    have _ : @ContinuousSMul ℝ F _ _ tq := by
      let _ : TopologicalSpace F := tq
      refine ⟨?_⟩
      have hcomp : (fun z : ℝ × F ↦ z.1 • z.2) =
          (fun z : 𝕜 × F ↦ z.1 • z.2) ∘ fun z : ℝ × F ↦ (algebraMap ℝ 𝕜 z.1, z.2) := by
        ext ⟨r, x⟩
        simp [algebraMap_smul]
      rw [hcomp]
      exact hsmulK.continuous_smul.comp
        ((continuous_algebraMap ℝ 𝕜).prodMap continuous_id)
    have _ : @LocallyConvexSpace ℝ F _ _ _ _ tq := hp.toLocallyConvexSpace
    have hle : tF ≤ tq := by
      refine (TauCeti.FinalLocallyConvexTopology.le_iff
        (fun i ↦ (f i).restrictScalars ℝ) tq).2 fun i ↦ ?_
      let _ : TopologicalSpace F := tq
      exact hp.continuous_of_continuous_comp (f i) fun _ ↦ hq i
    exact @Continuous.comp F F ℝ tF tq _ _ _ (hp.continuous_seminorm ())
      (continuous_id_of_le hle)

end FinalLocallyConvex

/-- Real version of the continuous-seminorm characterization for
`TauCeti.finalLocallyConvexTopology`. -/
theorem finalLocallyConvexTopology_continuous_seminorm_iff_real
    {ι : Type*} {E : ι → Type*} {F : Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, TopologicalSpace (E i)]
    [∀ i, IsTopologicalAddGroup (E i)] [AddCommGroup F] [Module ℝ F]
    (f : ∀ i, E i →ₗ[ℝ] F) (q : Seminorm ℝ F) :
    @Continuous F ℝ (TauCeti.finalLocallyConvexTopology f) _ q ↔
      ∀ i, Continuous (q.comp (f i)) :=
  finalLocallyConvexTopology_continuous_seminorm_iff (𝕜 := ℝ) f q

/-! ### 2. Barrelledness of final locally convex topologies -/

/-- The final locally convex topology generated by `𝕜`-linear maps from barrelled topological
additive groups is barrelled. -/
theorem barrelledSpace_finalLocallyConvexTopology
    {ι 𝕜 : Type*} [RCLike 𝕜] {E : ι → Type*} {F : Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)] [∀ i, Module ℝ (E i)]
    [∀ i, IsScalarTower ℝ 𝕜 (E i)] [∀ i, TopologicalSpace (E i)]
    [∀ i, IsTopologicalAddGroup (E i)] [∀ i, BarrelledSpace 𝕜 (E i)]
    [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    (f : ∀ i, E i →ₗ[𝕜] F) :
    @BarrelledSpace 𝕜 F _ _ _
      (TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ) := by
  let _ : TopologicalSpace F :=
    TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ
  refine ⟨fun q hq ↦ (finalLocallyConvexTopology_continuous_seminorm_iff f q).2 fun i ↦ ?_⟩
  have hlsc : LowerSemicontinuous (q.comp (f i)) :=
    hq.comp (TauCeti.FinalLocallyConvexTopology.continuous (fun j ↦ (f j).restrictScalars ℝ) i)
  exact Seminorm.continuous_of_lowerSemicontinuous (q.comp (f i)) hlsc

/-- Real version of barrelledness for `TauCeti.finalLocallyConvexTopology`. -/
theorem barrelledSpace_finalLocallyConvexTopology_real
    {ι : Type*} {E : ι → Type*} {F : Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, TopologicalSpace (E i)]
    [∀ i, IsTopologicalAddGroup (E i)] [∀ i, BarrelledSpace ℝ (E i)]
    [AddCommGroup F] [Module ℝ F] (f : ∀ i, E i →ₗ[ℝ] F) :
    @BarrelledSpace ℝ F _ _ _ (TauCeti.finalLocallyConvexTopology f) :=
  barrelledSpace_finalLocallyConvexTopology (𝕜 := ℝ) f

/-! ### 3. Semi-Montel spaces -/

/-- A topological `𝕜`-module is a **semi-Montel space** if the closure of every von Neumann bounded
subset is compact. -/
class SemiMontelSpace (𝕜 E : Type*) [SeminormedRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] : Prop where
  /-- The closure of every von Neumann bounded subset is compact. -/
  isCompact_closure_of_isVonNBounded :
    ∀ {B : Set E}, Bornology.IsVonNBounded 𝕜 B → IsCompact (closure B)

/-- Every closed von Neumann bounded subset of a semi-Montel space is compact. -/
theorem isCompact_of_isClosed_of_isVonNBounded {𝕜 E : Type*} [SeminormedRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [SemiMontelSpace 𝕜 E]
    {B : Set E} (hclosed : IsClosed B) (hbdd : Bornology.IsVonNBounded 𝕜 B) :
    IsCompact B :=
  hclosed.closure_eq ▸ SemiMontelSpace.isCompact_closure_of_isVonNBounded hbdd

/-- Over `RCLike 𝕜`, von Neumann boundedness with respect to `𝕜` is equivalent to von Neumann
boundedness with respect to `ℝ`. -/
theorem isVonNBounded_rclike_iff_real {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [ContinuousSMul 𝕜 E] {B : Set E} :
    Bornology.IsVonNBounded 𝕜 B ↔ Bornology.IsVonNBounded ℝ B :=
  ⟨fun h ↦ h.restrict_scalars ℝ, fun h ↦ h.extend_scalars 𝕜⟩

namespace SemiMontelSpace

/-- A topological `𝕜`-vector space that is semi-Montel over `ℝ` is semi-Montel over `𝕜`. -/
theorem of_real {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
    [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [SemiMontelSpace ℝ E] :
    SemiMontelSpace 𝕜 E where
  isCompact_closure_of_isVonNBounded hB :=
    SemiMontelSpace.isCompact_closure_of_isVonNBounded (hB.restrict_scalars ℝ)

/-- A topological `𝕜`-vector space with continuous scalar multiplication that is semi-Montel over
`𝕜` is semi-Montel over `ℝ`. -/
theorem to_real {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
    [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [ContinuousSMul 𝕜 E] [SemiMontelSpace 𝕜 E] :
    SemiMontelSpace ℝ E where
  isCompact_closure_of_isVonNBounded hB :=
    SemiMontelSpace.isCompact_closure_of_isVonNBounded (hB.extend_scalars 𝕜)

/-- In a `T1Space` regular space with continuous constant scalar multiplication, compactness of all
closed von Neumann bounded sets implies `SemiMontelSpace`. -/
theorem of_isCompact_closed {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [T1Space E] [RegularSpace E] [ContinuousConstSMul 𝕜 E]
    (h : ∀ {B : Set E}, IsClosed B → Bornology.IsVonNBounded 𝕜 B → IsCompact B) :
    SemiMontelSpace 𝕜 E where
  isCompact_closure_of_isVonNBounded hB := h isClosed_closure hB.closure

end SemiMontelSpace

/-- Every proper seminormed space over a nontrivially normed field is a semi-Montel space. -/
instance instSemiMontelSpaceOfProperSpace {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [ProperSpace E] :
    SemiMontelSpace 𝕜 E where
  isCompact_closure_of_isVonNBounded hB :=
    ((NormedSpace.isVonNBounded_iff 𝕜).mp hB).isCompact_closure

/-- Every finite-dimensional normed space over `RCLike 𝕜` is a semi-Montel space. -/
instance (priority := 100) instSemiMontelSpaceOfFiniteDimensional {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] :
    SemiMontelSpace 𝕜 E := by
  have _ : ProperSpace E := FiniteDimensional.proper 𝕜 E
  infer_instance

/-! ### 4. Banach–Steinhaus and semi-Montel strong-dual convergence -/

section StrongDualConvergence

/-- If a family `T : α → E →L[𝕜] F` converges pointwise along a nontrivial filter `l` to `L : E → F`
and is uniformly equicontinuous on a set `S ∈ l`, then `L` is continuous linear and `T` converges
uniformly to `L` on every compact subset of `E`. -/
theorem tendstoUniformlyOn_isCompact_of_uniformEquicontinuous
    {α 𝕜 E F : Type*} [Semiring 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]
    [AddCommGroup F] [Module 𝕜 F] [UniformSpace F]
    [ContinuousAdd F] [ContinuousConstSMul 𝕜 F] [T2Space F]
    {l : Filter α} [l.NeBot] {T : α → E →L[𝕜] F} {S : Set α} (hS : S ∈ l)
    (heq : UniformEquicontinuous (fun a : S ↦ (T a : E → F)))
    {L : E → F} (hpt : ∀ x, Tendsto (fun a ↦ T a x) l (𝓝 (L x))) :
    (∃ L_clm : E →L[𝕜] F, ∀ x, L_clm x = L x) ∧
      ∀ {K : Set E}, IsCompact K → TendstoUniformlyOn (fun a x ↦ T a x) L l K := by
  let lS : Filter S := Filter.comap (Subtype.val : S → α) l
  have hlS : lS.NeBot := Filter.NeBot.comap_of_range_mem inferInstance (by simpa using hS)
  have hptS : Tendsto (fun (a : S) (x : E) ↦ T a x) lS (𝓝 L) :=
    tendsto_pi_nhds.mpr fun x ↦ (hpt x).comp tendsto_comap
  have hL_ucont : UniformContinuous L :=
    hptS.uniformContinuous_of_uniformEquicontinuous heq
  let L_lm : E →ₗ[𝕜] F :=
    linearMapOfTendsto L (fun a ↦ (T a).toLinearMap) (tendsto_pi_nhds.mpr hpt)
  have hL_clm : ∃ L_clm : E →L[𝕜] F, ∀ x, L_clm x = L x :=
    ⟨⟨L_lm, hL_ucont.continuous⟩, fun _ ↦ rfl⟩
  refine ⟨hL_clm, fun {K} hK u hu ↦ ?_⟩
  obtain ⟨v, hv, hv_symm, hvvv⟩ := comp_comp_symm_mem_uniformity_sets hu
  have hw₁ : {p : E × E | ∀ a : S, (T a p.1, T a p.2) ∈ v} ∈ 𝓤 E := heq v hv
  have hw₂ : (fun p : E × E ↦ (L p.1, L p.2)) ⁻¹' v ∈ 𝓤 E := hL_ucont hv
  let w : SetRel E E :=
    {p : E × E | ∀ a : S, (T a p.1, T a p.2) ∈ v} ∩ (fun p : E × E ↦ (L p.1, L p.2)) ⁻¹' v
  have hw : w ∈ 𝓤 E := inter_mem hw₁ hw₂
  obtain ⟨t, _, hKt⟩ := hK.elim_nhds_subcover (fun y ↦ SetRel.ball w y)
    fun y _ ↦ SetRel.ball_mem_nhds y hw
  have ht_ev : ∀ᶠ a in l, ∀ y ∈ t, (L y, T a y) ∈ v := by
    refine t.eventually_all.2 fun y _ ↦ ?_
    have hball : SetRel.ball v (L y) ∈ 𝓝 (L y) := SetRel.ball_mem_nhds (L y) hv
    exact ((hpt y).eventually hball).mono fun a ha ↦ hv_symm.symm _ _ ha
  filter_upwards [hS, ht_ev] with a haS hat x hxK
  obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.1 (hKt hxK)
  have hLxLy : (L x, L y) ∈ v := hxy.2
  have hLyTay : (L y, T a y) ∈ v := hat y hyt
  have hTayTax : (T a y, T a x) ∈ v := hv_symm.symm _ _ (hxy.1 ⟨a, haS⟩)
  exact hvvv (SetRel.prodMk_mem_comp (SetRel.prodMk_mem_comp hLxLy hLyTay) hTayTax)

variable {𝕜 E : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E]
  [ContinuousSMul 𝕜 E] [BarrelledSpace 𝕜 E] [SemiMontelSpace 𝕜 E]

/-- On a barrelled semi-Montel space, a pointwise convergent filter of continuous linear functionals
that is pointwise bounded on a set in the filter converges in the strong dual topology. -/
theorem tendsto_strongDual_of_tendsto_pointwise {α : Type*} {l : Filter α} [l.NeBot]
    {T : α → StrongDual 𝕜 E} {L : E → 𝕜}
    (hpt : ∀ x : E, Tendsto (fun a ↦ T a x) l (𝓝 (L x)))
    (hbdd : ∃ S ∈ l, ∀ x : E, Bornology.IsVonNBounded 𝕜 ((fun a ↦ T a x) '' S)) :
    ∃ Tlim : StrongDual 𝕜 E, (∀ x, Tlim x = L x) ∧ Tendsto T l (𝓝 Tlim) := by
  obtain ⟨S, hS, hS_bdd⟩ := hbdd
  have heq : UniformEquicontinuous (fun a : S ↦ (T a : E → 𝕜)) := by
    refine PolynormableSpace.banach_steinhaus (𝓕 := fun a : S ↦ T a) fun x ↦ ?_
    convert hS_bdd x using 1
    ext y
    simp
  obtain ⟨⟨Tlim, hTlim⟩, hunif⟩ :=
    tendstoUniformlyOn_isCompact_of_uniformEquicontinuous hS heq hpt
  refine ⟨Tlim, hTlim, ?_⟩
  rw [(ContinuousLinearMap.isUniformEmbedding_toUniformOnFun (𝕜₁ := 𝕜) (𝕜₂ := 𝕜)
    (σ := RingHom.id 𝕜) (E := E) (F := 𝕜)).isEmbedding.tendsto_nhds_iff,
    UniformOnFun.tendsto_iff_tendstoUniformlyOn]
  intro B hB
  have hK : IsCompact (closure B) := SemiMontelSpace.isCompact_closure_of_isVonNBounded hB
  exact ((hunif hK).mono subset_closure).congr_right fun x _ ↦ (hTlim x).symm

/-- On a barrelled semi-Montel space, every pointwise convergent sequence in `StrongDual 𝕜 E`
converges in the strong dual topology. -/
theorem tendsto_strongDual_seq_of_tendsto_pointwise
    {u : ℕ → StrongDual 𝕜 E} {L : E → 𝕜}
    (hpt : ∀ x : E, Tendsto (fun n ↦ u n x) atTop (𝓝 (L x))) :
    ∃ Tlim : StrongDual 𝕜 E, (∀ x, Tlim x = L x) ∧ Tendsto u atTop (𝓝 Tlim) := by
  refine tendsto_strongDual_of_tendsto_pointwise hpt ⟨Set.univ, Filter.univ_mem, fun x ↦ ?_⟩
  simpa only [Set.image_univ] using (hpt x).isVonNBounded_range 𝕜

/-- On a barrelled semi-Montel space, any family of continuous linear functionals with pointwise
summable norms is unconditionally summable in `StrongDual 𝕜 E`, and its strong-dual sum agrees
pointwise with the scalar sum. -/
theorem hasSum_strongDual_of_summable_norm_pointwise {ι : Type*}
    {u : ι → StrongDual 𝕜 E} (hsum : ∀ x : E, Summable (fun i ↦ ‖u i x‖)) :
    ∃ T : StrongDual 𝕜 E, HasSum u T ∧ ∀ x : E, T x = ∑' i, u i x := by
  let F : Finset ι → StrongDual 𝕜 E := fun s ↦ ∑ i ∈ s, u i
  let L : E → 𝕜 := fun x ↦ ∑' i, u i x
  have hpt : ∀ x : E, Tendsto (fun s ↦ F s x) atTop (𝓝 (L x)) := by
    intro x
    have hs : Summable (fun i ↦ u i x) := Summable.of_norm (hsum x)
    have hF : (fun s : Finset ι ↦ F s x) = fun s ↦ ∑ i ∈ s, u i x := by
      ext s
      simp [F]
    rw [hF]
    exact hs.hasSum
  have hbdd : ∃ S ∈ (atTop : Filter (Finset ι)),
      ∀ x : E, Bornology.IsVonNBounded 𝕜 ((fun s ↦ F s x) '' S) := by
    refine ⟨Set.univ, Filter.univ_mem, fun x ↦ ?_⟩
    rw [NormedSpace.image_isVonNBounded_iff]
    refine ⟨∑' i, ‖u i x‖, fun s _ ↦ ?_⟩
    calc ‖F s x‖ = ‖∑ i ∈ s, u i x‖ := by simp [F]
      _ ≤ ∑ i ∈ s, ‖u i x‖ := norm_sum_le s (fun i ↦ u i x)
      _ ≤ ∑' i, ‖u i x‖ := (hsum x).sum_le_tsum s fun i _ ↦ norm_nonneg _
  obtain ⟨T, hTeq, hTlim⟩ := tendsto_strongDual_of_tendsto_pointwise hpt hbdd
  exact ⟨T, hTlim, hTeq⟩

/-- Two pointwise norm-summable families in `StrongDual 𝕜 E` on a barrelled semi-Montel space
whose pointwise sums agree are both summable and have equal sums in `StrongDual 𝕜 E`. -/
theorem strongDual_tsum_eq_of_pointwise_eq {ι κ : Type*}
    {u : ι → StrongDual 𝕜 E} {v : κ → StrongDual 𝕜 E}
    (hu : ∀ x : E, Summable (fun i ↦ ‖u i x‖))
    (hv : ∀ x : E, Summable (fun j ↦ ‖v j x‖))
    (heq : ∀ x : E, (∑' i, u i x) = ∑' j, v j x) :
    Summable u ∧ Summable v ∧ (∑' i, u i : StrongDual 𝕜 E) = ∑' j, v j := by
  obtain ⟨Tu, hTu, hTu_eq⟩ := hasSum_strongDual_of_summable_norm_pointwise hu
  obtain ⟨Tv, hTv, hTv_eq⟩ := hasSum_strongDual_of_summable_norm_pointwise hv
  refine ⟨hTu.summable, hTv.summable, ?_⟩
  rw [hTu.tsum_eq, hTv.tsum_eq]
  ext x
  rw [hTu_eq x, hTv_eq x, heq x]

end StrongDualConvergence

/-! ### 5. Regularity, strictness, and semi-Montel transfer for countable LF-spaces -/

section CountableLF

/-- Diagonal-seminorm regularity theorem: in a countable final locally convex topology generated
by `f : ∀ n, E n →ₗ[𝕜] F` covering `F`, a von Neumann bounded subset `B` lies in the range of a
single step `f N` whenever every sequence escaping the stages `range (f n)` can be separated by
continuous seminorms eventually vanishing on every stage. -/
theorem exists_subset_range_of_isVonNBounded_of_seminorm_sep
    {𝕜 : Type*} [RCLike 𝕜] {E : ℕ → Type*} {F : Type*}
    [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, Module ℝ (E n)]
    [∀ n, IsScalarTower ℝ 𝕜 (E n)] [∀ n, TopologicalSpace (E n)]
    [∀ n, IsTopologicalAddGroup (E n)]
    [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    (f : ∀ n, E n →ₗ[𝕜] F) (hcover : ∀ y : F, ∃ m, y ∈ Set.range (f m))
    {B : Set F}
    (hB : @Bornology.IsVonNBounded 𝕜 F _ _ _
      (TauCeti.finalLocallyConvexTopology fun n ↦ (f n).restrictScalars ℝ) B)
    (hsep : ∀ x : ℕ → F, (∀ n, x n ∈ B ∧ x n ∉ Set.range (f n)) →
      ∃ q : ℕ → Seminorm 𝕜 F,
        (∀ m, ∀ᶠ n in Filter.atTop, ∀ y : E m, q n (f m y) = 0) ∧
        (∀ n m, Continuous ((q n).comp (f m))) ∧
        (∀ n, 1 ≤ q n (x n))) :
    ∃ N : ℕ, B ⊆ Set.range (f N) := by
  classical
  by_contra hnot
  push Not at hnot
  have hex : ∀ n : ℕ, ∃ y, y ∈ B ∧ y ∉ Set.range (f n) := fun n ↦ Set.not_subset.1 (hnot n)
  choose x hx using hex
  obtain ⟨q, hq_zero, hq_cont, hq_one⟩ := hsep x hx
  let p : ℕ → Seminorm 𝕜 F := fun n ↦ ((n + 1 : ℕ) : ℝ≥0) • q n
  have hbdd_p : BddAbove (Set.range p) := by
    rw [Seminorm.bddAbove_range_iff]
    intro y
    obtain ⟨m, z, rfl⟩ := hcover y
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hq_zero m)
    refine ⟨((Finset.range N).sup p) (f m z), ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hn : n < N
    · exact Seminorm.le_finset_sup_apply (Finset.mem_range.2 hn)
    · have hqn : q n (f m z) = 0 := hN n (not_lt.1 hn) z
      have hpn : p n (f m z) = 0 := by simp [p, hqn]
      dsimp only
      rw [hpn]
      exact apply_nonneg _ _
  let Q : Seminorm 𝕜 F := ⨆ n : ℕ, p n
  have hQ_cont : @Continuous F ℝ
      (TauCeti.finalLocallyConvexTopology fun n ↦ (f n).restrictScalars ℝ) _ Q := by
    refine (finalLocallyConvexTopology_continuous_seminorm_iff f Q).2 fun m ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hq_zero m)
    have hcomp_eq : Q.comp (f m) = ((Finset.range N).sup p).comp (f m) := by
      ext z
      change Q (f m z) = ((Finset.range N).sup p) (f m z)
      rw [Seminorm.coe_iSup_eq hbdd_p, iSup_apply]
      refine le_antisymm ?_ ?_
      · refine ciSup_le fun n ↦ ?_
        by_cases hn : n < N
        · exact Seminorm.le_finset_sup_apply (Finset.mem_range.2 hn)
        · have hqn : q n (f m z) = 0 := hN n (not_lt.1 hn) z
          have hpn : p n (f m z) = 0 := by simp [p, hqn]
          rw [hpn]
          exact apply_nonneg _ _
      · refine Seminorm.finset_sup_apply_le (Real.iSup_nonneg fun n ↦ apply_nonneg (p n) _)
          fun n _ ↦ ?_
        exact le_ciSup (Seminorm.bddAbove_range_iff.1 hbdd_p (f m z)) n
    rw [hcomp_eq]
    have hfin : ((Finset.range N).sup p).comp (f m) =
        (Finset.range N).sup fun n ↦ (p n).comp (f m) := by
      ext z
      simp [Seminorm.finset_sup_apply]
    rw [hfin]
    exact Seminorm.continuous_finsetSup fun n _ ↦
      (hq_cont n m).const_smul ((n + 1 : ℕ) : ℝ≥0)
  let _ : TopologicalSpace F :=
    TauCeti.finalLocallyConvexTopology fun n ↦ (f n).restrictScalars ℝ
  have hball : Q.ball 0 1 ∈ 𝓝 (0 : F) := Seminorm.ball_mem_nhds hQ_cont one_pos
  obtain ⟨r, hr⟩ := absorbs_iff_norm.1 (hB hball)
  let c : 𝕜 := ((max r 1 : ℝ) : 𝕜)
  have hc_ge : r ≤ ‖c‖ := by
    have hpos : (0 : ℝ) ≤ max r 1 := le_trans zero_le_one (le_max_right r 1)
    simp [c, abs_of_nonneg hpos]
  have hB_sub : B ⊆ c • Q.ball 0 1 := hr c hc_ge
  obtain ⟨n, hn⟩ := exists_nat_gt ‖c‖
  obtain ⟨z, hz, hcz⟩ := hB_sub (hx n).1
  have hQ_le : Q (x n) ≤ ‖c‖ := by
    rw [← hcz, map_smul_eq_mul]
    have hz1 : Q z ≤ 1 := (Q.mem_ball_zero.1 hz).le
    calc ‖c‖ * Q z ≤ ‖c‖ * 1 := mul_le_mul_of_nonneg_left hz1 (norm_nonneg c)
      _ = ‖c‖ := mul_one _
  have hQ_ge : ((n + 1 : ℕ) : ℝ) ≤ Q (x n) := by
    have hle : p n (x n) ≤ Q (x n) := by
      rw [Seminorm.coe_iSup_eq hbdd_p, iSup_apply]
      exact le_ciSup (Seminorm.bddAbove_range_iff.1 hbdd_p (x n)) n
    have hpn : ((n + 1 : ℕ) : ℝ) ≤ p n (x n) := by
      change ((n + 1 : ℕ) : ℝ) ≤ (((n + 1 : ℕ) : ℝ≥0) : ℝ) * q n (x n)
      simpa using mul_le_mul_of_nonneg_left (hq_one n) (Nat.cast_nonneg (n + 1))
    exact hpn.trans hle
  have hlt : ‖c‖ < ((n + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  linarith

/-- A continuous linear map with a continuous linear left inverse is a topological embedding. -/
theorem isEmbedding_of_continuous_retraction {𝕜 E F : Type*} [Semiring 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [tE : TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [tF : TopologicalSpace F]
    (g : E →L[𝕜] F) (r : F →L[𝕜] E) (hrg : ∀ x, r (g x) = x) :
    Topology.IsEmbedding g := by
  refine ⟨⟨le_antisymm (continuous_iff_le_induced.1 g.continuous) ?_⟩,
    Function.LeftInverse.injective hrg⟩
  have hcomp : (r : F → E) ∘ (g : E → F) = id := funext hrg
  calc tF.induced g
      ≤ (tE.induced r).induced g := induced_mono (continuous_iff_le_induced.1 r.continuous)
    _ = tE.induced ((r : F → E) ∘ (g : E → F)) := induced_compose
    _ = tE := by rw [hcomp, induced_id]

/-- If `g : E →L[𝕜] F` admits a continuous linear left inverse `r : F →L[𝕜] E`, then the preimage
under `g` of any von Neumann bounded subset of `F` is von Neumann bounded in `E`. -/
theorem isVonNBounded_preimage_of_continuous_retraction {𝕜 E F : Type*} [NormedDivisionRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    (g : E →L[𝕜] F) (r : F →L[𝕜] E) (hrg : ∀ x, r (g x) = x)
    {B : Set F} (hB : Bornology.IsVonNBounded 𝕜 B) :
    Bornology.IsVonNBounded 𝕜 (g ⁻¹' B) := by
  refine (hB.image r).subset fun x hx ↦ ?_
  exact ⟨g x, hx, hrg x⟩

/-- If `g : E →L[𝕜] F` admits a continuous linear left inverse `r : F →L[𝕜] E`, then any von Neumann
bounded subset `B ⊆ Set.range g` is the image under `g` of a von Neumann bounded subset of `E`. -/
theorem exists_isVonNBounded_image_eq_of_continuous_retraction
    {𝕜 E F : Type*} [NormedDivisionRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    (g : E →L[𝕜] F) (r : F →L[𝕜] E) (hrg : ∀ x, r (g x) = x)
    {B : Set F} (hBr : B ⊆ Set.range g) (hB : Bornology.IsVonNBounded 𝕜 B) :
    ∃ B₀ : Set E, Bornology.IsVonNBounded 𝕜 B₀ ∧ g '' B₀ = B :=
  ⟨g ⁻¹' B, isVonNBounded_preimage_of_continuous_retraction g r hrg hB,
    Set.image_preimage_eq_iff.2 hBr⟩

/-- Semi-Montel transfer for regular Hausdorff final locally convex topologies: if `(F, tF)` is
Hausdorff, each generating space `E i` is semi-Montel, and every von Neumann bounded subset of `F`
is contained in the image of a von Neumann bounded subset of some `E i`, then `(F, tF)` is
semi-Montel. -/
theorem semiMontelSpace_finalLocallyConvexTopology
    {ι 𝕜 : Type*} [RCLike 𝕜] {E : ι → Type*} {F : Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)] [∀ i, Module ℝ (E i)]
    [∀ i, IsScalarTower ℝ 𝕜 (E i)] [∀ i, TopologicalSpace (E i)]
    [∀ i, SemiMontelSpace 𝕜 (E i)]
    [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    (f : ∀ i, E i →ₗ[𝕜] F)
    (hT2 : @T2Space F (TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ))
    (hreg : ∀ B : Set F,
      @Bornology.IsVonNBounded 𝕜 F _ _ _
        (TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ) B →
      ∃ (i : ι) (B₀ : Set (E i)), Bornology.IsVonNBounded 𝕜 B₀ ∧ B ⊆ f i '' B₀) :
    @SemiMontelSpace 𝕜 F _ _ _
      (TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ) := by
  let _ : TopologicalSpace F :=
    TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ
  have _ : T2Space F := hT2
  refine ⟨fun {B} hB ↦ ?_⟩
  obtain ⟨i, B₀, hB₀, hsub⟩ := hreg B hB
  have hK₀ : IsCompact (closure B₀) := SemiMontelSpace.isCompact_closure_of_isVonNBounded hB₀
  have hfi : Continuous (f i) :=
    TauCeti.FinalLocallyConvexTopology.continuous (fun j ↦ (f j).restrictScalars ℝ) i
  have hK : IsCompact (f i '' closure B₀) := hK₀.image hfi
  have hcl : closure B ⊆ f i '' closure B₀ :=
    closure_minimal (hsub.trans (Set.image_mono subset_closure)) hK.isClosed
  exact hK.of_isClosed_subset isClosed_closure hcl

/-- A continuous linear map `g : E →L[𝕜] F` whose composition with a continuous linear map
`r : F →L[𝕜] G` is a topological embedding is itself a topological embedding. -/
theorem isEmbedding_of_continuous_comp_eq {𝕜 E F G : Type*} [Semiring 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [tE : TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [tF : TopologicalSpace F]
    [AddCommGroup G] [Module 𝕜 G] [tG : TopologicalSpace G]
    (g : E →L[𝕜] F) (r : F →L[𝕜] G) {j : E →L[𝕜] G}
    (hj : Topology.IsEmbedding j) (hcomp : r.comp g = j) :
    Topology.IsEmbedding g := by
  have hcomp_fn : (r : F → G) ∘ (g : E → F) = j := by
    ext x; exact congrArg (fun L : E →L[𝕜] G ↦ L x) hcomp
  refine ⟨⟨le_antisymm (continuous_iff_le_induced.1 g.continuous) ?_⟩, ?_⟩
  · calc tF.induced g
        ≤ (tG.induced r).induced g := induced_mono (continuous_iff_le_induced.1 r.continuous)
      _ = tG.induced ((r : F → G) ∘ (g : E → F)) := induced_compose
      _ = tG.induced j := by rw [hcomp_fn]
      _ = tE := hj.eq_induced.symm
  · exact Function.Injective.of_comp (f := (r : F → G)) (by rw [hcomp_fn]; exact hj.injective)

/-- Completeness of a strict countable locally convex inductive limit (`Schaefer II.6.6`):
if `F` carries `TauCeti.finalLocallyConvexTopology f` for an increasing covering sequence
`f : ∀ n : ℕ, E n →ₗ[ℝ] F` of topological embeddings from complete locally convex uniform additive
groups `E n`, then `F` is complete. -/
theorem completeSpace_finalLocallyConvexTopology
    {E : ℕ → Type*} {F : Type*}
    [∀ n, AddCommGroup (E n)] [∀ n, Module ℝ (E n)]
    [∀ n, UniformSpace (E n)] [∀ n, IsUniformAddGroup (E n)]
    [∀ n, ContinuousSMul ℝ (E n)]
    [∀ n, CompleteSpace (E n)]
    [AddCommGroup F] [Module ℝ F]
    (f : ∀ n : ℕ, E n →ₗ[ℝ] F)
    (hcover : ∀ y : F, ∃ m : ℕ, y ∈ Set.range (f m))
    (hmono : ∀ {m n : ℕ}, m ≤ n → Set.range (f m) ⊆ Set.range (f n))
    (hemb : ∀ n : ℕ,
      @Topology.IsEmbedding (E n) F inferInstance (TauCeti.finalLocallyConvexTopology f) (f n))
    [uF : UniformSpace F] [hUF : IsUniformAddGroup F]
    (huF : uF.toTopologicalSpace = TauCeti.finalLocallyConvexTopology f) :
    @CompleteSpace F uF := by
  classical
  let _ : TopologicalSpace F := TauCeti.finalLocallyConvexTopology f
  let _ : ContinuousSMul ℝ F := inferInstance
  let _ : LocallyConvexSpace ℝ F := inferInstance
  let uF' : UniformSpace F := IsTopologicalAddGroup.rightUniformSpace F
  let _ : @IsUniformAddGroup F uF' _ := isUniformAddGroup_of_addCommGroup
  have hu_eq : uF = uF' := @IsUniformAddGroup.ext F _ uF uF' hUF inferInstance (by rw [huF])
  subst hu_eq
  refine ⟨fun {ℱ} hℱ ↦ ?_⟩
  have _ : ℱ.NeBot := hℱ.1
  have hℱ_diff : ∀ V ∈ (𝓝 (0 : F)), ∃ S ∈ ℱ, S - S ⊆ V := by
    intro V hV
    have hpre : (fun p : F × F ↦ p.2 - p.1) ⁻¹' V ∈ 𝓤 F := by
      rw [uniformity_eq_comap_nhds_zero F]
      exact Filter.mem_comap.2 ⟨V, hV, Subset.rfl⟩
    obtain ⟨S, hS, hSS⟩ := (cauchy_iff.1 hℱ).2 _ hpre
    refine ⟨S, hS, fun _ ⟨y, hy, x, hx, hyx⟩ ↦ hyx ▸ hSS (Set.mk_mem_prod hx hy)⟩
  have hstep_stage : ∃ N : ℕ, ∀ V ∈ (𝓝 (0 : F)), ∃ S ∈ ℱ, S ⊆ Set.range (f N) + V := by
    by_contra hnot
    push Not at hnot
    choose V hV_nhds hV_not using hnot
    have hU_ex : ∀ n : ℕ, ∃ U : Set F, (0 : F) ∈ U ∧ IsOpen U ∧ AbsConvex ℝ U ∧ U ⊆ V n :=
      fun n ↦ by
        obtain ⟨U, ⟨h0, hopen, hbal, hconv⟩, hsub⟩ :=
          (nhds_hasBasis_absConvex_open ℝ F).mem_iff.1 (hV_nhds n)
        exact ⟨U, h0, hopen, ⟨hbal, hconv⟩, hsub⟩
    choose U hU_zero hU_open hU_abs hU_sub using hU_ex
    have hU_nhds : ∀ n : ℕ, U n ∈ (𝓝 (0 : F)) := fun n ↦ (hU_open n).mem_nhds (hU_zero n)
    let W : Set F := ⋂ n : ℕ, Set.range (f n) + (1 / 2 : ℝ) • U n
    have hW_zero : (0 : F) ∈ W := Set.mem_iInter.2 fun n ↦
      ⟨0, ⟨0, map_zero (f n)⟩, 0, ⟨0, hU_zero n, smul_zero _⟩, add_zero _⟩
    have hW_bal : Balanced ℝ W := balanced_iInter fun n ↦
      Balanced.add (fun a _ _ ⟨y, ⟨z, hy⟩, hyx⟩ ↦ by
        rw [← hyx, ← hy]
        exact ⟨a • z, LinearMap.map_smul (f n) a z⟩) ((hU_abs n).1.smul (1 / 2 : ℝ))
    have hW_conv : Convex ℝ W := convex_iInter fun n ↦
      (LinearMap.range (f n)).convex.add ((hU_abs n).2.smul _)
    have hW_abs : Absorbent ℝ W := by
      intro x
      obtain ⟨m, xm, rfl⟩ := hcover x
      let Ufin : Finset ℕ := Finset.range m
      let Vint : Set F := ⋂ n ∈ Ufin, (1 / 2 : ℝ) • U n
      have hVint_nhds : Vint ∈ (𝓝 (0 : F)) := (Filter.biInter_finset_mem Ufin).mpr fun n _ ↦
        (set_smul_mem_nhds_zero_iff (by norm_num : (1 / 2 : ℝ) ≠ 0)).2 (hU_nhds n)
      obtain ⟨r, hr_pos, hr⟩ := (absorbent_nhds_zero (𝕜 := ℝ) hVint_nhds (f m xm)).exists_pos
      refine absorbs_iff_norm.2 ⟨r, fun a ha ↦ ?_⟩
      have ha_abs : r ≤ |a| := by simpa [Real.norm_eq_abs] using ha
      have ha_ne : a ≠ 0 := abs_pos.mp (hr_pos.trans_le ha_abs)
      refine Set.singleton_subset_iff.2
        ((Set.mem_smul_set_iff_inv_smul_mem₀ ha_ne W _).2 (Set.mem_iInter.2 fun n ↦ ?_))
      by_cases hmn : m ≤ n
      · exact ⟨a⁻¹ • f m xm, hmono hmn ⟨a⁻¹ • xm, LinearMap.map_smul (f m) a⁻¹ xm⟩,
          0, ⟨0, hU_zero n, smul_zero _⟩, add_zero _⟩
      · have hn_lt : n ∈ Ufin := Finset.mem_range.2 (Nat.lt_of_not_ge hmn)
        have hmem_Vint : a⁻¹ • f m xm ∈ Vint := by
          obtain ⟨y, hy, hay⟩ := Set.mem_smul_set.1 (hr a ha (Set.mem_singleton (f m xm)))
          rw [← hay, inv_smul_smul₀ ha_ne]
          exact hy
        exact ⟨0, ⟨0, map_zero (f n)⟩, a⁻¹ • f m xm,
          (Set.mem_iInter₂.1 hmem_Vint) n hn_lt, zero_add _⟩
    let q : Seminorm ℝ F := gaugeSeminorm hW_bal hW_conv hW_abs
    have hq_cont : Continuous q := by
      refine (finalLocallyConvexTopology_continuous_seminorm_iff_real f q).2 fun m ↦ ?_
      refine Seminorm.continuous' (r := 1) ?_
      have hU_fin : (1 / 2 : ℝ) • (⋂ n ∈ Finset.range m, U n) ∈ (𝓝 (0 : F)) :=
        (set_smul_mem_nhds_zero_iff (by norm_num : (1 / 2 : ℝ) ≠ 0)).2
          ((Filter.biInter_finset_mem (Finset.range m)).mpr fun n _ ↦ hU_nhds n)
      refine Filter.mem_of_superset (((TauCeti.FinalLocallyConvexTopology.continuous f
          m).continuousAt).preimage_mem_nhds (by simpa [map_zero] using hU_fin)) fun y hy ↦ ?_
      rw [Seminorm.mem_closedBall_zero, Seminorm.comp_apply]
      refine gauge_le_one_of_mem (Set.mem_iInter.2 fun n ↦ ?_)
      by_cases hmn : m ≤ n
      · exact ⟨f m y, hmono hmn ⟨y, rfl⟩, 0, ⟨0, hU_zero n, smul_zero _⟩, add_zero _⟩
      · have hn_lt : n < m := Nat.lt_of_not_ge hmn
        obtain ⟨z, hz, hzy⟩ := Set.mem_smul_set.1 hy
        have hz_n : z ∈ U n := Set.mem_iInter₂.1 hz n hn_lt
        exact ⟨0, ⟨0, map_zero (f n)⟩, f m y,
          by simpa [one_div, ← hzy] using Set.smul_mem_smul_set (a := (2⁻¹ : ℝ)) hz_n, zero_add _⟩
    have hW1_nhds : (1 / 2 : ℝ) • q.ball 0 1 ∈ (𝓝 (0 : F)) :=
      (set_smul_mem_nhds_zero_iff (by norm_num : (1 / 2 : ℝ) ≠ 0)).2
        (q.ball_mem_nhds hq_cont one_pos)
    obtain ⟨S, hS_mem, hSS⟩ := hℱ_diff _ hW1_nhds
    obtain ⟨x₀, hx₀⟩ := hℱ.1.nonempty_of_mem hS_mem
    obtain ⟨n, xn, rfl⟩ := hcover x₀
    have hSn : S ⊆ Set.range (f n) + V n := by
      intro x hx
      obtain ⟨z, hz, hzx⟩ := Set.mem_smul_set.1 (hSS (Set.sub_mem_sub hx hx₀))
      have hqz : q z < 1 := q.mem_ball_zero.1 hz
      have hq_diff : q (x - f n xn) < 1 := by
        rw [← hzx, map_smul_eq_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        linarith
      obtain ⟨y, hyW, hy_seg⟩ := mem_openSegment_of_gauge_lt_one hW_abs hq_diff
      obtain ⟨rn, hrn, un, hun, hrnu⟩ :=
        Set.mem_iInter.1 (hW_conv.openSegment_subset hW_zero hyW hy_seg) n
      have hsum_eq : x = (f n xn + rn) + un := by
        change rn + un = x - f n xn at hrnu
        rw [add_assoc, hrnu, add_sub_cancel]
      have hrg : f n xn + rn ∈ Set.range (f n) :=
        (LinearMap.range (f n)).add_mem ⟨xn, rfl⟩ hrn
      have hun_V : un ∈ V n := by
        refine hU_sub n ?_
        obtain ⟨w, hw, hw_eq⟩ := hun
        rw [← hw_eq]
        exact (hU_abs n).1.smul_mem (by norm_num) hw
      exact hsum_eq ▸ Set.add_mem_add hrg hun_V
    exact hV_not n S hS_mem hSn
  obtain ⟨N, hN⟩ := hstep_stage
  let φ : E N →+ F := (f N).toAddMonoidHom
  have hφ_uind : IsUniformInducing φ :=
    AddMonoidHom.isUniformInducing_of_isInducing (hemb N).isInducing
  let 𝒢 : Filter (E N) := Filter.comap (f N) (ℱ + 𝓝 0)
  have h𝒢_ne : 𝒢.NeBot := by
    rw [Filter.comap_neBot_iff]
    intro T hT
    obtain ⟨S, hS, V, hV, hSV⟩ := Filter.mem_add.1 hT
    obtain ⟨S', hS', hS'_sub⟩ := hN (-V) (neg_mem_nhds_zero F hV)
    obtain ⟨y, hyS, hyS'⟩ := hℱ.1.nonempty_of_mem (Filter.inter_mem hS hS')
    obtain ⟨z, ⟨x, rfl⟩, w, hw, hzw⟩ := hS'_sub hyS'
    change f N x + w = y at hzw
    have hw_V : -w ∈ V := by simpa using hw
    refine ⟨x, hSV ?_⟩
    rw [show f N x = y + (-w) by rw [← hzw]; abel]
    exact Set.add_mem_add hyS hw_V
  have hℱ_nhds_cauchy : Cauchy (ℱ + 𝓝 (0 : F)) := by
    rw [IsUniformAddGroup.cauchy_iff_tendsto]
    refine ⟨inferInstance, ?_⟩
    intro U hU
    obtain ⟨W₀, hW₀_nhds, hW₀_add⟩ := exists_nhds_zero_half hU
    obtain ⟨W₁, hW₁_nhds, hW₁_sub⟩ := exists_nhds_zero_quarter hW₀_nhds
    let W₂ : Set F := W₁ ∩ -W₁
    have hW₂_nhds : W₂ ∈ 𝓝 (0 : F) := Filter.inter_mem hW₁_nhds (neg_mem_nhds_zero F hW₁_nhds)
    obtain ⟨S, hS, hSS⟩ := hℱ_diff W₀ hW₀_nhds
    refine Filter.mem_prod_iff.2 ⟨S + W₂, Filter.mem_add.2 ⟨S, hS, W₂, hW₂_nhds, Subset.rfl⟩,
      S + W₂, Filter.mem_add.2 ⟨S, hS, W₂, hW₂_nhds, Subset.rfl⟩, ?_⟩
    rintro ⟨a, b⟩ ⟨⟨s₁, hs₁, w₁, hw₁, rfl⟩, ⟨s₂, hs₂, w₂, hw₂, rfl⟩⟩
    have hdiff_eq : (s₁ + w₁) - (s₂ + w₂) = (s₁ - s₂) + (w₁ + (-w₂)) := by abel
    rw [Set.mem_preimage, hdiff_eq]
    have hw_diff : w₁ + (-w₂) ∈ W₀ := by
      have hz : (0 : F) ∈ W₁ := mem_of_mem_nhds hW₁_nhds
      simpa using hW₁_sub hw₁.1 hw₂.2 hz hz
    exact hW₀_add _ (hSS (Set.sub_mem_sub hs₁ hs₂)) _ hw_diff
  have h𝒢_cauchy : Cauchy 𝒢 := hℱ_nhds_cauchy.comap hφ_uind.comap_uniformity.le
  obtain ⟨x₀, hx₀⟩ := CompleteSpace.complete h𝒢_cauchy
  refine ⟨f N x₀, ?_⟩
  have htend_lim : Tendsto (f N) 𝒢 (𝓝 (f N x₀)) :=
    ((TauCeti.FinalLocallyConvexTopology.continuous f N).tendsto x₀).comp hx₀
  have hcluster : ClusterPt (f N x₀) (ℱ + 𝓝 (0 : F)) :=
    ClusterPt.mono (ClusterPt.of_le_nhds' htend_lim (h𝒢_ne.map (f N))) Filter.map_comap_le
  have hlim_add : ℱ + 𝓝 (0 : F) ≤ 𝓝 (f N x₀) :=
    le_nhds_of_cauchy_adhp hℱ_nhds_cauchy hcluster
  have hℱ_le : ℱ ≤ ℱ + 𝓝 (0 : F) := fun S hS ↦ by
    obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_add.1 hS
    exact Filter.mem_of_superset hA fun x hx ↦ hAB ⟨x, hx, 0, mem_of_mem_nhds hB, add_zero x⟩
  exact hℱ_le.trans hlim_add

/-- `RCLike` wrapper for `completeSpace_finalLocallyConvexTopology`. -/
theorem completeSpace_finalLocallyConvexTopology_rclike
    {𝕜 : Type*} [RCLike 𝕜] {E : ℕ → Type*} {F : Type*}
    [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, Module ℝ (E n)]
    [∀ n, IsScalarTower ℝ 𝕜 (E n)]
    [∀ n, UniformSpace (E n)] [∀ n, IsUniformAddGroup (E n)]
    [∀ n, ContinuousSMul ℝ (E n)]
    [∀ n, CompleteSpace (E n)]
    [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    (f : ∀ n : ℕ, E n →ₗ[𝕜] F)
    (hcover : ∀ y : F, ∃ m : ℕ, y ∈ Set.range (f m))
    (hmono : ∀ {m n : ℕ}, m ≤ n → Set.range (f m) ⊆ Set.range (f n))
    (hemb : ∀ n : ℕ,
      @Topology.IsEmbedding (E n) F inferInstance
        (TauCeti.finalLocallyConvexTopology fun k ↦ (f k).restrictScalars ℝ) (f n))
    [uF : UniformSpace F] [hUF : IsUniformAddGroup F]
    (huF : uF.toTopologicalSpace =
      TauCeti.finalLocallyConvexTopology fun k ↦ (f k).restrictScalars ℝ) :
    @CompleteSpace F uF :=
  completeSpace_finalLocallyConvexTopology (fun n ↦ (f n).restrictScalars ℝ) hcover hmono hemb huF

end CountableLF

/-! ### 6. Concrete witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section ConcreteWitnesses

/-- `EuclideanSpace ℂ (Fin 2)` is a barrelled space over `ℂ`. -/
theorem euclideanSpace_fin2_barrelledSpace :
    BarrelledSpace ℂ (EuclideanSpace ℂ (Fin 2)) :=
  inferInstance

/-- `EuclideanSpace ℂ (Fin 2)` is a semi-Montel space over `ℂ`. -/
theorem euclideanSpace_fin2_semiMontelSpace :
    SemiMontelSpace ℂ (EuclideanSpace ℂ (Fin 2)) :=
  inferInstance

/-- Concrete witness of `hasSum_strongDual_of_summable_norm_pointwise` on
`EuclideanSpace ℂ (Fin 2)`: the geometric series of coordinate functionals
`n ↦ (1 / 2) ^ n • proj 0 + (1 / 3) ^ n • proj 1` converges unconditionally in
`StrongDual ℂ (EuclideanSpace ℂ (Fin 2))` to `x ↦ 2 * x 0 + (3 / 2) * x 1`. -/
theorem euclideanSpace_fin2_geometric_strongDual_hasSum :
    let u : ℕ → StrongDual ℂ (EuclideanSpace ℂ (Fin 2)) := fun n ↦
      ((1 / 2 : ℂ) ^ n) • EuclideanSpace.proj (0 : Fin 2) +
        ((1 / 3 : ℂ) ^ n) • EuclideanSpace.proj (1 : Fin 2)
    ∃ T : StrongDual ℂ (EuclideanSpace ℂ (Fin 2)),
      HasSum u T ∧ ∀ x : EuclideanSpace ℂ (Fin 2), T x = 2 * x 0 + (3 / 2 : ℂ) * x 1 := by
  intro u
  have hhalf_norm : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hthird_norm : ‖(1 / 3 : ℂ)‖ < 1 := by norm_num
  have hsum : ∀ x : EuclideanSpace ℂ (Fin 2), Summable fun n ↦ ‖u n x‖ := by
    intro x
    have h1 : Summable fun n : ℕ ↦ ((1 / 2 : ℝ) ^ n) * ‖x 0‖ :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right ‖x 0‖
    have h2 : Summable fun n : ℕ ↦ ((1 / 3 : ℝ) ^ n) * ‖x 1‖ :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right ‖x 1‖
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (h1.add h2)
    simp only [u, add_apply, smul_apply, EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul]
    calc ‖(1 / 2 : ℂ) ^ n * x 0 + (1 / 3 : ℂ) ^ n * x 1‖
        ≤ ‖(1 / 2 : ℂ) ^ n * x 0‖ + ‖(1 / 3 : ℂ) ^ n * x 1‖ := norm_add_le _ _
      _ = (1 / 2 : ℝ) ^ n * ‖x 0‖ + (1 / 3 : ℝ) ^ n * ‖x 1‖ := by
        simp [norm_pow]
  obtain ⟨T, hT, hTeq⟩ := hasSum_strongDual_of_summable_norm_pointwise hsum
  refine ⟨T, hT, fun x ↦ ?_⟩
  rw [hTeq x]
  have hs1 : Summable fun n : ℕ ↦ (1 / 2 : ℂ) ^ n * x 0 :=
    (summable_geometric_of_norm_lt_one hhalf_norm).mul_right (x 0)
  have hs2 : Summable fun n : ℕ ↦ (1 / 3 : ℂ) ^ n * x 1 :=
    (summable_geometric_of_norm_lt_one hthird_norm).mul_right (x 1)
  have hrew : (fun n : ℕ ↦ u n x) =
      fun n : ℕ ↦ (1 / 2 : ℂ) ^ n * x 0 + (1 / 3 : ℂ) ^ n * x 1 := by
    ext n
    simp [u, EuclideanSpace.proj]
  rw [hrew, hs1.tsum_add hs2, tsum_mul_right, tsum_mul_right,
    tsum_geometric_of_norm_lt_one hhalf_norm, tsum_geometric_of_norm_lt_one hthird_norm]
  ring

end ConcreteWitnesses

end NumberTheory.HeckeAnalytic
