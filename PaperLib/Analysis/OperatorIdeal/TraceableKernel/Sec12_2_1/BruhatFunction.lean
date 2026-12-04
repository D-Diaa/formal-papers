module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import Mathlib.Topology.Algebra.ProperAction.Basic

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.ProperAction.CompactlyGenerated
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.UrysohnsLemma

/-!
# Bruhat Functions, Orbit Integrals, and Kernel Lifting for Proper Group Actions

This module develops Bourbaki's Bruhat function construction and orbit-integration theory for a
proper continuous action of a locally compact topological group `G` on a locally compact Hausdorff
σ-compact space `X`, together with its closed-subgroup specialization to quotients `G ⧸ H` of
locally compact Hausdorff σ-compact abelian groups and its product-kernel lifting ("indentation")
calculus.

## Main declarations

- `ProperSMul.properSMul_iff_isProperMap_pair_swap`, `ProperSMul.sigmaCompactSpace_quotient`,
  `ProperSMul.exists_isCompact_image_superset`: topological properties of proper group actions and
  their orbit quotients.
- `ProperSMul.HasProperOrbitSupport`, `ProperSMul.hasProperOrbitSupport_def`,
  `ProperSMul.hasProperOrbitSupport_iff_isCompact_preimage`,
  `ProperSMul.HasCompactSupport.hasProperOrbitSupport`, `ProperSMul.HasProperOrbitSupport.mono`,
  `ProperSMul.HasProperOrbitSupport.smul_comp_quotient`,
  `ProperSMul.HasProperOrbitSupport.mul_comp_quotient`,
  `ProperSMul.HasProperOrbitSupport.hasCompactSupport_smul_comp_quotient`,
  `ProperSMul.HasProperOrbitSupport.hasCompactSupport_mul_comp_quotient`,
  `ProperSMul.HasProperOrbitSupport.comp_ofReal`, `ProperSMul.HasProperOrbitSupport.sqrt`:
  proper orbit support predicate and stability.
- `ProperSMul.orbitIntegral`, `ProperSMul.orbitIntegral_def`,
  `ProperSMul.hasCompactSupport_smul_inv_of_hasProperOrbitSupport`,
  `ProperSMul.integrable_smul_inv_of_hasProperOrbitSupport`,
  `ProperSMul.continuous_orbitIntegral`, `ProperSMul.orbitIntegral_smul`,
  `ProperSMul.orbitIntegral_pos_of_exists_pos`, `ProperSMul.orbitIntegralDescent`,
  `ProperSMul.orbitIntegralDescent_def`, `ProperSMul.orbitIntegralDescent_mk`,
  `ProperSMul.orbitIntegralLinearMap`, `ProperSMul.orbitIntegralLinearMap_apply`,
  `ProperSMul.orbitIntegralLinearMap_apply_mk`, `ProperSMul.orbitIntegralLinearMap_mono`:
  orbit averaging, continuity, left-invariance, and descent to `C_c(X / G, ℝ)`.
- `ProperSMul.IsBruhatFunction`, `ProperSMul.isBruhatFunction_iff`,
  `ProperSMul.IsBruhatFunction.integrable_smul_inv`,
  `ProperSMul.IsBruhatFunction.continuous_sqrt`,
  `ProperSMul.IsBruhatFunction.hasProperOrbitSupport_sqrt`,
  `ProperSMul.IsBruhatFunction.orbitIntegral_smul_comp_quotient`,
  `ProperSMul.IsBruhatFunction.orbitIntegral_mul_comp_quotient_complex`,
  `ProperSMul.IsBruhatFunction.liftCompactlySupported`,
  `ProperSMul.IsBruhatFunction.liftCompactlySupported_apply`,
  `ProperSMul.IsBruhatFunction.liftCompactlySupported_mono`,
  `ProperSMul.IsBruhatFunction.orbitIntegralLinearMap_liftCompactlySupported`,
  `ProperSMul.surjective_orbitIntegralLinearMap`, `ProperSMul.exists_isBruhatFunction`:
  Bruhat functions, square-root regularity, right-inverse lifting from `X / G` to `X`, and general
  existence theorem.
- `ProperSMul.liftKernel`, `ProperSMul.liftKernel_apply`, `ProperSMul.continuous_liftKernel`,
  `ProperSMul.hasCompactSupport_liftKernel`,
  `ProperSMul.IsBruhatFunction.continuous_sqrt_liftKernel`,
  `ProperSMul.IsBruhatFunction.hasCompactSupport_sqrt_liftKernel`,
  `ProperSMul.IsBruhatFunction.integral_integral_liftKernel`:
  lifting continuous kernels on `(X / G) × (X / G)` to `X × X`.
- `QuotientGroup.orbitQuotientHomeomorph`, `QuotientGroup.exists_bruhatFunction_real`,
  `QuotientGroup.exists_bruhatFunction_complex`: closed-subgroup specialization on `G ⧸ H` for
  locally compact Hausdorff σ-compact abelian groups.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped CompactlySupported Pointwise

namespace ProperSMul

/-! ### Proper Action Topology and Orbit Quotients -/

section Topology

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace G] [TopologicalSpace X]

/-- A group action is proper in Mathlib's convention `(g, x) ↦ (g • x, x)` if and only if
the Bourbaki action map `(g, x) ↦ (x, g • x)` is proper. -/
theorem properSMul_iff_isProperMap_pair_swap :
    ProperSMul G X ↔ IsProperMap (fun gx : G × X ↦ (gx.2, gx.1 • gx.2)) := by
  rw [properSMul_iff]
  constructor
  · intro h
    simpa [Function.comp_def] using (Homeomorph.prodComm X X).isProperMap.comp h
  · intro h
    simpa [Function.comp_def] using (Homeomorph.prodComm X X).isProperMap.comp h

omit [TopologicalSpace G] in
/-- The orbit quotient of a σ-compact space by a group action is σ-compact. -/
theorem sigmaCompactSpace_quotient [SigmaCompactSpace X] :
    SigmaCompactSpace (Quotient (MulAction.orbitRel G X)) :=
  ⟨⟨fun n ↦ Quotient.mk (MulAction.orbitRel G X) '' compactCovering X n,
    fun n ↦ (isCompact_compactCovering X n).image continuous_quot_mk, by
      rw [← Set.image_iUnion, iUnion_compactCovering, Set.image_univ,
        Quotient.mk_surjective.range_eq]⟩⟩

/-- Every compact subset of the orbit quotient `X / G` of a locally compact `G`-space is covered by
the image of a compact subset of `X`. -/
theorem exists_isCompact_image_superset [LocallyCompactSpace X] [ContinuousSMul G X]
    {C : Set (Quotient (MulAction.orbitRel G X))} (hC : IsCompact C) :
    ∃ K : Set X, IsCompact K ∧ C ⊆ Quotient.mk (MulAction.orbitRel G X) '' K := by
  let π : X → Quotient (MulAction.orbitRel G X) := Quotient.mk (MulAction.orbitRel G X)
  have hopen : IsOpenQuotientMap π := MulAction.isOpenQuotientMap_quotientMk
  choose K hKc hKnhds using fun x : X ↦ exists_compact_mem_nhds x
  have hcov : C ⊆ ⋃ x : X, interior (π '' K x) := by
    intro q _
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    exact mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr
      (hopen.isOpenMap.image_mem_nhds (hKnhds x))⟩
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover (fun x ↦ interior (π '' K x))
    (fun _ ↦ isOpen_interior) hcov
  refine ⟨⋃ x ∈ s, K x, s.isCompact_biUnion fun x _ ↦ hKc x, hs.trans ?_⟩
  intro q hq
  obtain ⟨x, hxs, hqx⟩ := mem_iUnion₂.mp hq
  obtain ⟨y, hyK, rfl⟩ := interior_subset hqx
  exact ⟨y, mem_biUnion hxs hyK, rfl⟩

end Topology

/-! ### Proper Orbit Support -/

section ProperOrbitSupport

variable (G : Type*) {X E : Type*} [Group G] [MulAction G X] [TopologicalSpace X]

/-- A function `f : X → E` has *proper orbit support* with respect to the action of `G` on `X` if
for every compact `K ⊆ X`, the intersection of `tsupport f` with the `G`-saturation
`π⁻¹(π(K))` is compact. -/
def HasProperOrbitSupport [Zero E] (f : X → E) : Prop :=
  ∀ K : Set X, IsCompact K →
    IsCompact (tsupport f ∩
      Quotient.mk (MulAction.orbitRel G X) ⁻¹' (Quotient.mk (MulAction.orbitRel G X) '' K))

variable {G}

theorem hasProperOrbitSupport_def [Zero E] (f : X → E) :
    HasProperOrbitSupport G f ↔
      ∀ K : Set X, IsCompact K →
        IsCompact (tsupport f ∩
          Quotient.mk (MulAction.orbitRel G X) ⁻¹'
            (Quotient.mk (MulAction.orbitRel G X) '' K)) :=
  Iff.rfl

/-- For a proper action on a locally compact space, `HasProperOrbitSupport G f` is
equivalent to compactness of `tsupport f ∩ π⁻¹(C)` for every compact `C ⊆ X / G`. -/
theorem hasProperOrbitSupport_iff_isCompact_preimage [TopologicalSpace G]
    [LocallyCompactSpace X] [ProperSMul G X] [Zero E] {f : X → E} :
    HasProperOrbitSupport G f ↔
      ∀ C : Set (Quotient (MulAction.orbitRel G X)), IsCompact C →
        IsCompact (tsupport f ∩ Quotient.mk (MulAction.orbitRel G X) ⁻¹' C) := by
  let π : X → Quotient (MulAction.orbitRel G X) := Quotient.mk (MulAction.orbitRel G X)
  constructor
  · intro hf C hC
    obtain ⟨K, hK, hCK⟩ := exists_isCompact_image_superset (G := G) hC
    have hclosed : IsClosed (tsupport f ∩ π ⁻¹' C) :=
      (isClosed_tsupport f).inter (hC.isClosed.preimage continuous_quot_mk)
    exact (hf K hK).of_isClosed_subset hclosed
      (inter_subset_inter_right _ (preimage_mono hCK))
  · intro h K hK
    exact h (π '' K) (hK.image continuous_quot_mk)

/-- Every compactly supported function on a proper `G`-space has proper orbit support. -/
theorem HasCompactSupport.hasProperOrbitSupport [TopologicalSpace G] [ProperSMul G X] [Zero E]
    {f : X → E} (hf : HasCompactSupport f) : HasProperOrbitSupport G f := by
  intro K hK
  let π : X → Quotient (MulAction.orbitRel G X) := Quotient.mk (MulAction.orbitRel G X)
  have hπK : IsCompact (π '' K) := hK.image continuous_quot_mk
  have hclosed : IsClosed (π ⁻¹' (π '' K)) := hπK.isClosed.preimage continuous_quot_mk
  exact hf.of_isClosed_subset ((isClosed_tsupport f).inter hclosed) inter_subset_left

/-- Proper orbit support is monotone with respect to inclusion of `tsupport`. -/
theorem HasProperOrbitSupport.mono [Zero E] {E' : Type*} [Zero E'] {f : X → E} {g : X → E'}
    (hf : HasProperOrbitSupport G f) (hsub : tsupport g ⊆ tsupport f) :
    HasProperOrbitSupport G g := by
  intro K hK
  have hEq : tsupport g ∩
      Quotient.mk (MulAction.orbitRel G X) ⁻¹' (Quotient.mk (MulAction.orbitRel G X) '' K) =
      tsupport g ∩ (tsupport f ∩
        Quotient.mk (MulAction.orbitRel G X) ⁻¹'
          (Quotient.mk (MulAction.orbitRel G X) '' K)) := by
    ext x
    exact ⟨fun hx ↦ ⟨hx.1, hsub hx.1, hx.2⟩, fun hx ↦ ⟨hx.1, hx.2.2⟩⟩
  rw [hEq]
  exact (hf K hK).inter_left (isClosed_tsupport g)

/-- Scaling a function with proper orbit support by an orbit-invariant function preserves proper
orbit support. -/
theorem HasProperOrbitSupport.smul_comp_quotient {R : Type*} [Zero R] [Zero E] [SMulWithZero R E]
    {f : X → R} (hf : HasProperOrbitSupport G f)
    (u : Quotient (MulAction.orbitRel G X) → E) :
    HasProperOrbitSupport G (fun x ↦ f x • u (Quotient.mk (MulAction.orbitRel G X) x)) :=
  hf.mono (tsupport_smul_subset_left f (u ∘ Quotient.mk (MulAction.orbitRel G X)))

/-- Multiplying a function with proper orbit support by an orbit-invariant function preserves proper
orbit support. -/
theorem HasProperOrbitSupport.mul_comp_quotient [MulZeroClass E] {f : X → E}
    (hf : HasProperOrbitSupport G f) (u : Quotient (MulAction.orbitRel G X) → E) :
    HasProperOrbitSupport G (fun x ↦ f x * u (Quotient.mk (MulAction.orbitRel G X) x)) :=
  hf.mono (tsupport_mul_subset_left)

/-- Scaling a function with proper orbit support by the pullback of a compactly supported function
on `X / G` yields a compactly supported function on `X`. -/
theorem HasProperOrbitSupport.hasCompactSupport_smul_comp_quotient [TopologicalSpace G]
    [LocallyCompactSpace X] [ProperSMul G X]
    {R : Type*} [Zero R] [Zero E] [SMulWithZero R E] {f : X → R}
    (hf : HasProperOrbitSupport G f) {u : Quotient (MulAction.orbitRel G X) → E}
    (hu : HasCompactSupport u) :
    HasCompactSupport (fun x ↦ f x • u (Quotient.mk (MulAction.orbitRel G X) x)) := by
  let π : X → Quotient (MulAction.orbitRel G X) := Quotient.mk (MulAction.orbitRel G X)
  have hcomp : IsCompact (tsupport f ∩ π ⁻¹' tsupport u) :=
    (hasProperOrbitSupport_iff_isCompact_preimage.mp hf) (tsupport u) hu
  refine hcomp.of_isClosed_subset (isClosed_tsupport _) ?_
  intro x hx
  refine ⟨tsupport_smul_subset_left f (u ∘ π) hx, ?_⟩
  have h2 : x ∈ tsupport (u ∘ π) := tsupport_smul_subset_right f (u ∘ π) hx
  exact tsupport_comp_subset_preimage u continuous_quot_mk h2

/-- Multiplying a function with proper orbit support by the pullback of a compactly supported
function on `X / G` yields a compactly supported function on `X`. -/
theorem HasProperOrbitSupport.hasCompactSupport_mul_comp_quotient [TopologicalSpace G]
    [LocallyCompactSpace X] [ProperSMul G X] [MulZeroClass E] {f : X → E}
    (hf : HasProperOrbitSupport G f) {u : Quotient (MulAction.orbitRel G X) → E}
    (hu : HasCompactSupport u) :
    HasCompactSupport (fun x ↦ f x * u (Quotient.mk (MulAction.orbitRel G X) x)) := by
  let π : X → Quotient (MulAction.orbitRel G X) := Quotient.mk (MulAction.orbitRel G X)
  have hcomp : IsCompact (tsupport f ∩ π ⁻¹' tsupport u) :=
    (hasProperOrbitSupport_iff_isCompact_preimage.mp hf) (tsupport u) hu
  refine hcomp.of_isClosed_subset (isClosed_tsupport _) ?_
  intro x hx
  refine ⟨tsupport_mul_subset_left hx, ?_⟩
  have h2 : x ∈ tsupport (u ∘ π) := tsupport_mul_subset_right hx
  exact tsupport_comp_subset_preimage u continuous_quot_mk h2

/-- Coercing a real-valued function with proper orbit support to `ℂ` preserves proper orbit
support. -/
theorem HasProperOrbitSupport.comp_ofReal {f : X → ℝ} (hf : HasProperOrbitSupport G f) :
    HasProperOrbitSupport G (fun x ↦ (f x : ℂ)) := by
  refine hf.mono ?_
  rw [tsupport, tsupport]
  refine closure_mono fun x hx ↦ ?_
  simp only [Function.mem_support, ne_eq, Complex.ofReal_eq_zero] at hx ⊢
  exact hx

/-- Applying `Real.sqrt` to a real-valued function with proper orbit support preserves proper
orbit support. -/
theorem HasProperOrbitSupport.sqrt {f : X → ℝ} (hf : HasProperOrbitSupport G f) :
    HasProperOrbitSupport G (fun x ↦ Real.sqrt (f x)) := by
  refine hf.mono ?_
  rw [tsupport, tsupport]
  refine closure_mono fun x hx ↦ ?_
  simp only [Function.mem_support, ne_eq] at hx ⊢
  intro hfx
  exact hx (by rw [hfx, Real.sqrt_zero])

end ProperOrbitSupport

/-! ### Orbit Integrals -/

section OrbitIntegral

variable (G : Type*) {X E : Type*} [Group G] [MulAction G X] [MeasurableSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The orbit integral of a function `f : X → E` with respect to a measure `μG` on `G`,
defined by `x ↦ ∫ g : G, f (g⁻¹ • x) ∂μG`. -/
def orbitIntegral (μG : Measure G) (f : X → E) (x : X) : E :=
  ∫ g : G, f (g⁻¹ • x) ∂μG

variable {G}

theorem orbitIntegral_def (μG : Measure G) (f : X → E) (x : X) :
    orbitIntegral G μG f x = ∫ g : G, f (g⁻¹ • x) ∂μG :=
  rfl

/-- The orbit integral of a pointwise nonnegative real function is nonnegative. -/
theorem orbitIntegral_nonneg {μG : Measure G} {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) (x : X) :
    0 ≤ orbitIntegral G μG f x :=
  integral_nonneg fun g ↦ hf (g⁻¹ • x)

omit [MeasurableSpace G] [NormedSpace ℝ E] in
/-- Along any orbit slice of a function with proper orbit support, the function
`g ↦ f (g⁻¹ • x)` has compact support in `G`. -/
theorem hasCompactSupport_smul_inv_of_hasProperOrbitSupport [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace X] [ProperSMul G X] {f : X → E}
    (hf : HasProperOrbitSupport G f) (x : X) :
    HasCompactSupport (fun g : G ↦ f (g⁻¹ • x)) := by
  let L : Set X := tsupport f ∩
    Quotient.mk (MulAction.orbitRel G X) ⁻¹' (Quotient.mk (MulAction.orbitRel G X) '' {x})
  have hLc : IsCompact L := hf {x} isCompact_singleton
  have hTc : IsCompact {g : G | (g • L ∩ {x}).Nonempty} :=
    ProperSMul.isCompact_setOfPred_inter_nonempty hLc isCompact_singleton
  refine HasCompactSupport.of_support_subset_isCompact hTc fun g hg ↦ ?_
  have hmemL : g⁻¹ • x ∈ L := by
    refine ⟨subset_tsupport f hg, ?_⟩
    exact ⟨x, rfl, Quotient.sound ⟨g, smul_inv_smul g x⟩⟩
  exact ⟨x, mem_smul_set.mpr ⟨g⁻¹ • x, hmemL, smul_inv_smul g x⟩, rfl⟩

omit [NormedSpace ℝ E] in
/-- Every continuous function with proper orbit support is integrable along every orbit with
respect to any measure finite on compact sets. -/
theorem integrable_smul_inv_of_hasProperOrbitSupport [TopologicalSpace G] [IsTopologicalGroup G]
    [BorelSpace G] [TopologicalSpace X] [ProperSMul G X] (μG : Measure G)
    [IsFiniteMeasureOnCompacts μG] {f : X → E} (hf : Continuous f)
    (hsupp : HasProperOrbitSupport G f) (x : X) :
    Integrable (fun g : G ↦ f (g⁻¹ • x)) μG :=
  (hf.comp (continuous_inv.smul continuous_const)).integrable_of_hasCompactSupport
    (hasCompactSupport_smul_inv_of_hasProperOrbitSupport hsupp x)

/-- Continuity of the orbit integral (Bourbaki, *Integration*, Ch. VII, §2, n.1, Prop. 1):
for a proper action on a weakly locally compact space, the orbit integral of a continuous function
with proper orbit support is continuous on `X`. -/
theorem continuous_orbitIntegral [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]
    [TopologicalSpace X] [WeaklyLocallyCompactSpace X] [ProperSMul G X] (μG : Measure G)
    [IsFiniteMeasureOnCompacts μG] {f : X → E} (hf : Continuous f)
    (hsupp : HasProperOrbitSupport G f) :
    Continuous (orbitIntegral G μG f) := by
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  obtain ⟨K, hKc, hKnhds⟩ := exists_compact_mem_nhds x₀
  let L : Set X := tsupport f ∩
    Quotient.mk (MulAction.orbitRel G X) ⁻¹' (Quotient.mk (MulAction.orbitRel G X) '' K)
  have hLc : IsCompact L := hsupp K hKc
  let T : Set G := {g : G | (g • L ∩ K).Nonempty}
  have hTc : IsCompact T := ProperSMul.isCompact_setOfPred_inter_nonempty hLc hKc
  have hcontOn : ContinuousOn (orbitIntegral G μG f) K := by
    refine continuousOn_integral_of_compact_support hTc ?_ ?_
    · exact (hf.comp (continuous_snd.inv.smul continuous_fst)).continuousOn
    · intro x g hxK hgT
      by_contra hne
      have hmemL : g⁻¹ • x ∈ L := by
        refine ⟨subset_tsupport f hne, ?_⟩
        exact ⟨x, hxK, Quotient.sound ⟨g, smul_inv_smul g x⟩⟩
      exact hgT ⟨x, mem_smul_set.mpr ⟨g⁻¹ • x, hmemL, smul_inv_smul g x⟩, hxK⟩
  exact hcontOn.continuousAt hKnhds

/-- Left-invariance of `μG` implies `G`-invariance of the orbit integral on `X`. -/
theorem orbitIntegral_smul [MeasurableMul G] (μG : Measure G) [μG.IsMulLeftInvariant]
    (f : X → E) (s : G) (x : X) :
    orbitIntegral G μG f (s • x) = orbitIntegral G μG f x := by
  have heq : (fun g : G ↦ f (g⁻¹ • (s • x))) = fun g : G ↦ f ((s⁻¹ * g)⁻¹ • x) := by
    ext g
    rw [mul_inv_rev, inv_inv, mul_smul]
  rw [orbitIntegral_def, heq, integral_mul_left_eq_self (fun g : G ↦ f (g⁻¹ • x)) s⁻¹]
  rfl

/-- Strict positivity of the orbit integral of a nonnegative continuous function with proper orbit
support that is strictly positive at some point of the orbit. -/
theorem orbitIntegral_pos_of_exists_pos [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]
    [TopologicalSpace X] [ProperSMul G X] (μG : Measure G)
    [IsFiniteMeasureOnCompacts μG] [μG.IsOpenPosMeasure] {f : X → ℝ}
    (hf : Continuous f) (hnonneg : ∀ y, 0 ≤ f y) (hsupp : HasProperOrbitSupport G f)
    {x : X} (hpos : ∃ g : G, 0 < f (g⁻¹ • x)) :
    0 < orbitIntegral G μG f x := by
  obtain ⟨g₀, hg₀⟩ := hpos
  exact Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (hf.comp (continuous_inv.smul continuous_const))
    (hasCompactSupport_smul_inv_of_hasProperOrbitSupport hsupp x)
    (fun g ↦ hnonneg (g⁻¹ • x)) hg₀.ne'

variable (G) in
/-- The descent of the orbit integral `orbitIntegral G μG f` to the orbit quotient `X / G`. -/
def orbitIntegralDescent [MeasurableMul G]
    (μG : Measure G) [μG.IsMulLeftInvariant] (f : X → E) :
    Quotient (MulAction.orbitRel G X) → E :=
  Quotient.lift (orbitIntegral G μG f) fun _ _ ⟨g, hg⟩ ↦ by
    dsimp only at hg
    rw [← hg, orbitIntegral_smul]

theorem orbitIntegralDescent_def [MeasurableMul G] (μG : Measure G) [μG.IsMulLeftInvariant]
    (f : X → E) :
    orbitIntegralDescent G μG f =
      Quotient.lift (s := MulAction.orbitRel G X) (orbitIntegral G μG f) fun _ _ ⟨g, hg⟩ ↦ by
        dsimp only at hg
        rw [← hg, orbitIntegral_smul] :=
  rfl

@[simp, grind =]
theorem orbitIntegralDescent_mk [MeasurableMul G] (μG : Measure G) [μG.IsMulLeftInvariant]
    (f : X → E) (x : X) :
    orbitIntegralDescent G μG f (Quotient.mk (MulAction.orbitRel G X) x) =
      orbitIntegral G μG f x :=
  rfl

/-- The descended orbit integral of a continuous function with proper orbit support is continuous
on `X / G`. -/
theorem continuous_orbitIntegralDescent [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]
    [TopologicalSpace X] [WeaklyLocallyCompactSpace X] [ProperSMul G X] (μG : Measure G)
    [IsFiniteMeasureOnCompacts μG] [μG.IsMulLeftInvariant] {f : X → E}
    (hf : Continuous f) (hsupp : HasProperOrbitSupport G f) :
    Continuous (orbitIntegralDescent G μG f) :=
  continuous_quot_lift _ (continuous_orbitIntegral μG hf hsupp)

/-- The descended orbit integral of a compactly supported function has compact support on
`X / G`. -/
theorem hasCompactSupport_orbitIntegralDescent [TopologicalSpace G] [TopologicalSpace X]
    [ProperSMul G X] [MeasurableMul G] (μG : Measure G) [μG.IsMulLeftInvariant] {f : X → E}
    (hf : HasCompactSupport f) :
    HasCompactSupport (orbitIntegralDescent G μG f) := by
  let π : X → Quotient (MulAction.orbitRel G X) := Quotient.mk (MulAction.orbitRel G X)
  refine HasCompactSupport.of_support_subset_isCompact (hf.image continuous_quot_mk) ?_
  intro q hq
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  rw [Function.mem_support, orbitIntegralDescent_mk, orbitIntegral_def] at hq
  by_contra hnot
  apply hq
  have hzero : ∀ g : G, f (g⁻¹ • x) = 0 := by
    intro g
    by_contra hne
    exact hnot ⟨g⁻¹ • x, subset_tsupport f hne, Quotient.sound ⟨g⁻¹, rfl⟩⟩
  simp [hzero]

variable (G) in
/-- Orbit averaging as a linear map `C_c(X, ℝ) →ₗ[ℝ] C_c(X / G, ℝ)`. -/
def orbitIntegralLinearMap [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]
    [TopologicalSpace X] [WeaklyLocallyCompactSpace X] [ProperSMul G X]
    (μG : Measure G) [IsFiniteMeasureOnCompacts μG] [μG.IsMulLeftInvariant] :
    C_c(X, ℝ) →ₗ[ℝ] C_c(Quotient (MulAction.orbitRel G X), ℝ) where
  toFun f :=
    { toFun := orbitIntegralDescent G μG f
      continuous_toFun := continuous_orbitIntegralDescent μG f.continuous
        (HasCompactSupport.hasProperOrbitSupport (G := G) f.hasCompactSupport)
      hasCompactSupport' := hasCompactSupport_orbitIntegralDescent μG f.hasCompactSupport }
  map_add' f g := by
    ext q
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    simp only [CompactlySupportedContinuousMap.coe_add, Pi.add_apply,
      CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk, orbitIntegralDescent_mk,
      orbitIntegral_def]
    exact integral_add
      (integrable_smul_inv_of_hasProperOrbitSupport μG f.continuous
        (HasCompactSupport.hasProperOrbitSupport (G := G) f.hasCompactSupport) x)
      (integrable_smul_inv_of_hasProperOrbitSupport μG g.continuous
        (HasCompactSupport.hasProperOrbitSupport (G := G) g.hasCompactSupport) x)
  map_smul' c f := by
    ext q
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    simp only [CompactlySupportedContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul,
      CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk, orbitIntegralDescent_mk,
      orbitIntegral_def, RingHom.id_apply]
    exact integral_const_mul c (fun g : G ↦ f (g⁻¹ • x))

theorem orbitIntegralLinearMap_apply [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]
    [TopologicalSpace X] [WeaklyLocallyCompactSpace X] [ProperSMul G X] (μG : Measure G)
    [IsFiniteMeasureOnCompacts μG] [μG.IsMulLeftInvariant] (f : C_c(X, ℝ))
    (q : Quotient (MulAction.orbitRel G X)) :
    orbitIntegralLinearMap G μG f q = orbitIntegralDescent G μG f q :=
  rfl

@[simp, grind =]
theorem orbitIntegralLinearMap_apply_mk [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]
    [TopologicalSpace X] [WeaklyLocallyCompactSpace X] [ProperSMul G X] (μG : Measure G)
    [IsFiniteMeasureOnCompacts μG] [μG.IsMulLeftInvariant] (f : C_c(X, ℝ)) (x : X) :
    orbitIntegralLinearMap G μG f (Quotient.mk (MulAction.orbitRel G X) x) =
      orbitIntegral G μG f x :=
  rfl

/-- Orbit averaging `orbitIntegralLinearMap G μG` is monotone on `C_c(X, ℝ)`. -/
theorem orbitIntegralLinearMap_mono [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]
    [TopologicalSpace X] [WeaklyLocallyCompactSpace X] [ProperSMul G X] (μG : Measure G)
    [IsFiniteMeasureOnCompacts μG] [μG.IsMulLeftInvariant] {f g : C_c(X, ℝ)} (hfg : f ≤ g) :
    orbitIntegralLinearMap G μG f ≤ orbitIntegralLinearMap G μG g := by
  intro q
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  simp only [orbitIntegralLinearMap_apply_mk, orbitIntegral_def]
  exact integral_mono
    (integrable_smul_inv_of_hasProperOrbitSupport μG f.continuous
      (HasCompactSupport.hasProperOrbitSupport (G := G) f.hasCompactSupport) x)
    (integrable_smul_inv_of_hasProperOrbitSupport μG g.continuous
      (HasCompactSupport.hasProperOrbitSupport (G := G) g.hasCompactSupport) x)
    (fun s ↦ hfg (s⁻¹ • x))

end OrbitIntegral

/-! ### Bruhat Functions and Existence -/

section BruhatFunction

variable (G : Type*) {X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]
  [MeasurableSpace G]

/-- A real-valued function `u₀ : X → ℝ` is a *Bruhat function* for the action of `G` on `X` with
respect to `μG` if it is continuous, nonnegative, has proper orbit support, and satisfies
`∫ g, u₀ (g⁻¹ • x) ∂μG = 1` for all `x ∈ X`. -/
structure IsBruhatFunction (μG : Measure G) (u₀ : X → ℝ) : Prop where
  /-- Continuity on `X`. -/
  continuous : Continuous u₀
  /-- Pointwise nonnegativity. -/
  nonneg : ∀ x : X, 0 ≤ u₀ x
  /-- Properness of the quotient map on `tsupport u₀`. -/
  hasProperOrbitSupport : HasProperOrbitSupport G u₀
  /-- Unit orbit integral at every point. -/
  orbitIntegral_eq_one : ∀ x : X, orbitIntegral G μG u₀ x = 1

variable {G}

theorem isBruhatFunction_iff (μG : Measure G) (u₀ : X → ℝ) :
    IsBruhatFunction G μG u₀ ↔
      Continuous u₀ ∧ (∀ x : X, 0 ≤ u₀ x) ∧ HasProperOrbitSupport G u₀ ∧
        (∀ x : X, orbitIntegral G μG u₀ x = 1) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Orbit slices of a Bruhat function are integrable with respect to any measure finite on compact
sets. -/
theorem IsBruhatFunction.integrable_smul_inv [TopologicalSpace G] [IsTopologicalGroup G]
    [BorelSpace G] [ProperSMul G X] {μG : Measure G} [IsFiniteMeasureOnCompacts μG]
    {u₀ : X → ℝ} (hu₀ : IsBruhatFunction G μG u₀) (x : X) :
    Integrable (fun g : G ↦ u₀ (g⁻¹ • x)) μG :=
  integrable_smul_inv_of_hasProperOrbitSupport μG hu₀.continuous hu₀.hasProperOrbitSupport x

/-- The pointwise square root of a Bruhat function is continuous. -/
theorem IsBruhatFunction.continuous_sqrt {μG : Measure G} {u₀ : X → ℝ}
    (hu₀ : IsBruhatFunction G μG u₀) :
    Continuous (fun x ↦ Real.sqrt (u₀ x)) :=
  hu₀.continuous.sqrt

/-- The pointwise square root of a Bruhat function has proper orbit support. -/
theorem IsBruhatFunction.hasProperOrbitSupport_sqrt {μG : Measure G} {u₀ : X → ℝ}
    (hu₀ : IsBruhatFunction G μG u₀) :
    HasProperOrbitSupport G (fun x ↦ Real.sqrt (u₀ x)) :=
  hu₀.hasProperOrbitSupport.sqrt

/-- For any function `u` on `X / G` valued in a real Banach space `E`, multiplying its pullback by
a Bruhat function `u₀` produces an orbit-integrable function whose orbit integral recovers `u`. -/
theorem IsBruhatFunction.orbitIntegral_smul_comp_quotient [TopologicalSpace G]
    [IsTopologicalGroup G] [BorelSpace G] [ProperSMul G X] {μG : Measure G}
    [IsFiniteMeasureOnCompacts μG] {u₀ : X → ℝ} (hu₀ : IsBruhatFunction G μG u₀)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (u : Quotient (MulAction.orbitRel G X) → E) (x : X) :
    Integrable (fun g : G ↦ u₀ (g⁻¹ • x) • u (Quotient.mk (MulAction.orbitRel G X) (g⁻¹ • x))) μG ∧
      ∫ g : G, u₀ (g⁻¹ • x) • u (Quotient.mk (MulAction.orbitRel G X) (g⁻¹ • x)) ∂μG =
        u (Quotient.mk (MulAction.orbitRel G X) x) := by
  have heq : (fun g : G ↦ u₀ (g⁻¹ • x) • u (Quotient.mk (MulAction.orbitRel G X) (g⁻¹ • x))) =
      fun g : G ↦ u₀ (g⁻¹ • x) • u (Quotient.mk (MulAction.orbitRel G X) x) := by
    ext g
    congr 2
    exact Quotient.sound ⟨g⁻¹, rfl⟩
  rw [heq]
  refine ⟨(hu₀.integrable_smul_inv x).smul_const _, ?_⟩
  rw [integral_smul_const, ← orbitIntegral_def, hu₀.orbitIntegral_eq_one x, one_smul]

/-- Complex-valued lifting identity: for any function `u : X / G → ℂ`, multiplying `u ∘ π` by a
Bruhat function `u₀` yields an orbit-integrable function whose orbit integral equals `u (π x)`. -/
theorem IsBruhatFunction.orbitIntegral_mul_comp_quotient_complex [TopologicalSpace G]
    [IsTopologicalGroup G] [BorelSpace G] [ProperSMul G X] {μG : Measure G}
    [IsFiniteMeasureOnCompacts μG] {u₀ : X → ℝ} (hu₀ : IsBruhatFunction G μG u₀)
    (u : Quotient (MulAction.orbitRel G X) → ℂ) (x : X) :
    Integrable (fun g : G ↦
        (u₀ (g⁻¹ • x) : ℂ) * u (Quotient.mk (MulAction.orbitRel G X) (g⁻¹ • x))) μG ∧
      ∫ g : G, (u₀ (g⁻¹ • x) : ℂ) * u (Quotient.mk (MulAction.orbitRel G X) (g⁻¹ • x)) ∂μG =
        u (Quotient.mk (MulAction.orbitRel G X) x) := by
  simpa only [Complex.real_smul] using hu₀.orbitIntegral_smul_comp_quotient u x

/-- Multiplying the pullback of `φ ∈ C_c(X / G, ℝ)` by a Bruhat function `u₀` defines a linear
section `C_c(X / G, ℝ) →ₗ[ℝ] C_c(X, ℝ)` of orbit averaging. -/
def IsBruhatFunction.liftCompactlySupported [TopologicalSpace G] [LocallyCompactSpace X]
    [ProperSMul G X] {μG : Measure G} {u₀ : X → ℝ}
    (hu₀ : IsBruhatFunction G μG u₀) :
    C_c(Quotient (MulAction.orbitRel G X), ℝ) →ₗ[ℝ] C_c(X, ℝ) where
  toFun φ :=
    { toFun := fun x ↦ u₀ x * φ (Quotient.mk (MulAction.orbitRel G X) x)
      continuous_toFun := hu₀.continuous.mul (φ.continuous.comp continuous_quot_mk)
      hasCompactSupport' :=
        hu₀.hasProperOrbitSupport.hasCompactSupport_mul_comp_quotient φ.hasCompactSupport }
  map_add' φ ψ := by
    ext x
    simp [mul_add]
  map_smul' c φ := by
    ext x
    simp only [CompactlySupportedContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul,
      CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk, RingHom.id_apply]
    ring

@[simp, grind =]
theorem IsBruhatFunction.liftCompactlySupported_apply [TopologicalSpace G] [LocallyCompactSpace X]
    [ProperSMul G X] {μG : Measure G} {u₀ : X → ℝ}
    (hu₀ : IsBruhatFunction G μG u₀) (φ : C_c(Quotient (MulAction.orbitRel G X), ℝ)) (x : X) :
    hu₀.liftCompactlySupported φ x = u₀ x * φ (Quotient.mk (MulAction.orbitRel G X) x) :=
  rfl

/-- `liftCompactlySupported` preserves pointwise order on `C_c(X / G, ℝ)`. -/
theorem IsBruhatFunction.liftCompactlySupported_mono [TopologicalSpace G] [LocallyCompactSpace X]
    [ProperSMul G X] {μG : Measure G} {u₀ : X → ℝ}
    (hu₀ : IsBruhatFunction G μG u₀) {φ ψ : C_c(Quotient (MulAction.orbitRel G X), ℝ)}
    (h : φ ≤ ψ) : hu₀.liftCompactlySupported φ ≤ hu₀.liftCompactlySupported ψ :=
  fun x ↦ mul_le_mul_of_nonneg_left (h (Quotient.mk (MulAction.orbitRel G X) x)) (hu₀.nonneg x)

/-- `liftCompactlySupported` is a right inverse to `orbitIntegralLinearMap`. -/
@[simp]
theorem IsBruhatFunction.orbitIntegralLinearMap_liftCompactlySupported [TopologicalSpace G]
    [IsTopologicalGroup G] [BorelSpace G] [LocallyCompactSpace X] [ProperSMul G X]
    {μG : Measure G} [IsFiniteMeasureOnCompacts μG] [μG.IsMulLeftInvariant] {u₀ : X → ℝ}
    (hu₀ : IsBruhatFunction G μG u₀) (φ : C_c(Quotient (MulAction.orbitRel G X), ℝ)) :
    orbitIntegralLinearMap G μG (hu₀.liftCompactlySupported φ) = φ := by
  ext q
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  simp only [orbitIntegralLinearMap_apply_mk, orbitIntegral_def, liftCompactlySupported_apply]
  simpa only [smul_eq_mul] using (hu₀.orbitIntegral_smul_comp_quotient φ x).2

variable (G X) in
/-- Existence of Bruhat functions (Bourbaki, *Integration*, Ch. VII, §2, n.4, Prop. 8):
every proper action of a topological group `G` equipped with a Haar measure `μG` on a locally
compact Hausdorff σ-compact space `X` admits a Bruhat function `u₀ : X → ℝ`. -/
theorem exists_isBruhatFunction [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]
    [LocallyCompactSpace X] [T2Space X] [SigmaCompactSpace X]
    [ProperSMul G X] (μG : Measure G) [μG.IsHaarMeasure] :
    ∃ u₀ : X → ℝ, IsBruhatFunction G μG u₀ := by
  let Q := Quotient (MulAction.orbitRel G X)
  let π : X → Q := Quotient.mk (MulAction.orbitRel G X)
  have hopen : IsOpenQuotientMap π := MulAction.isOpenQuotientMap_quotientMk
  have hQlc : LocallyCompactSpace Q := hopen.locallyCompactSpace
  have hQsc : SigmaCompactSpace Q := sigmaCompactSpace_quotient
  have hQpara : ParacompactSpace Q := inferInstance
  have hQnorm : NormalSpace Q := inferInstance
  -- Pick a nonnegative compactly supported bump `ψ q` on `X` equal to `1` at a chosen lift of `q`.
  have hψ_ex : ∀ q : Q, ∃ ψ : C_c(X, ℝ), (∀ x, 0 ≤ ψ x) ∧ ∃ x, π x = q ∧ 0 < ψ x := by
    intro q
    obtain ⟨x, hx⟩ := Quotient.exists_rep q
    obtain ⟨g, hg1, hgsupp, -, hgIcc⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen (isCompact_singleton (x := x))
        isOpen_univ (subset_univ _)
    refine ⟨⟨g, hgsupp⟩, fun y ↦ (hgIcc y).1, x, hx, ?_⟩
    change 0 < g x
    rw [hg1 rfl]
    exact zero_lt_one
  choose ψ hψ_nonneg hψ_pos using hψ_ex
  let U : Q → Set Q := fun q ↦ π '' {y : X | 0 < ψ q y}
  have hU_open : ∀ q : Q, IsOpen (U q) := fun q ↦
    hopen.isOpenMap _ (isOpen_lt continuous_const (ψ q).continuous)
  have hU_cov : (univ : Set Q) ⊆ ⋃ q : Q, U q := by
    intro q _
    obtain ⟨x, hxq, hxpos⟩ := hψ_pos q
    exact mem_iUnion.mpr ⟨q, x, hxpos, hxq⟩
  obtain ⟨ρ, hρ_sub⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U hU_open hU_cov
  let g : Q → X → ℝ := fun q x ↦ ρ q (π x) * ψ q x
  have hg_cont : ∀ q, Continuous (g q) := fun q ↦
    ((ρ q).continuous.comp continuous_quot_mk).mul (ψ q).continuous
  have hg_nonneg : ∀ q x, 0 ≤ g q x := fun q x ↦ mul_nonneg (ρ.nonneg q (π x)) (hψ_nonneg q x)
  have hg_lf : LocallyFinite fun q ↦ Function.support (g q) := by
    refine (ρ.locallyFinite.preimage_continuous continuous_quot_mk).subset fun q x hx ↦ ?_
    simp only [Function.mem_support, ne_eq, g] at hx
    exact left_ne_zero_of_mul hx
  let f : X → ℝ := fun x ↦ ∑ᶠ q : Q, g q x
  have hf_cont : Continuous f :=
    continuous_finsum hg_cont hg_lf
  have hf_nonneg : ∀ x, 0 ≤ f x := fun x ↦ finsum_nonneg fun q ↦ hg_nonneg q x
  have hf_supp : HasProperOrbitSupport G f := by
    intro K hK
    have hπK : IsCompact (π '' K) := hK.image continuous_quot_mk
    obtain ⟨K', hK', hKK'⟩ := exists_compact_superset hπK
    have hfin : {q : Q | (tsupport (ρ q) ∩ K').Nonempty}.Finite :=
      ρ.locallyFinite_tsupport.finite_nonempty_inter_compact hK'
    let F : Finset Q := hfin.toFinset
    let L : Set X := ⋃ q ∈ F, tsupport (ψ q)
    have hLc : IsCompact L := F.isCompact_biUnion fun q _ ↦ (ψ q).hasCompactSupport
    have hsub : tsupport f ∩ π ⁻¹' (π '' K) ⊆ L := by
      intro x ⟨hxf, hxK⟩
      have hxV : x ∈ π ⁻¹' interior K' := hKK' hxK
      have hopenV : IsOpen (π ⁻¹' interior K') := isOpen_interior.preimage continuous_quot_mk
      have hxcl : x ∈ closure (Function.support f ∩ π ⁻¹' interior K') := by
        rw [tsupport, mem_closure_iff] at hxf
        rw [mem_closure_iff]
        intro W hW hxW
        obtain ⟨y, hyW, hyf⟩ := hxf (W ∩ π ⁻¹' interior K') (hW.inter hopenV) ⟨hxW, hxV⟩
        exact ⟨y, hyW.1, hyf, hyW.2⟩
      have hsubL : Function.support f ∩ π ⁻¹' interior K' ⊆ L := by
        intro y ⟨hyf, hyV⟩
        rw [Function.mem_support] at hyf
        obtain ⟨q, hqne⟩ : ∃ q : Q, g q y ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hyf (by simp [f, hall])
        have hqF : q ∈ F := by
          rw [Finite.mem_toFinset]
          exact ⟨π y, subset_tsupport (ρ q) (left_ne_zero_of_mul hqne), interior_subset hyV⟩
        exact mem_biUnion hqF (subset_tsupport (ψ q) (right_ne_zero_of_mul hqne))
      exact (closure_mono hsubL).trans hLc.isClosed.closure_subset hxcl
    exact hLc.of_isClosed_subset
      ((isClosed_tsupport f).inter (hπK.isClosed.preimage continuous_quot_mk)) hsub
  -- Every orbit contains a point where `f` is strictly positive.
  have hf_orbit_pos : ∀ x : X, ∃ s : G, 0 < f (s⁻¹ • x) := by
    intro x
    obtain ⟨q, hqpos⟩ := ρ.exists_pos (mem_univ (π x))
    have hmemU : π x ∈ U q := hρ_sub q (subset_tsupport (ρ q) hqpos.ne')
    obtain ⟨y, hypos, hπy⟩ := hmemU
    obtain ⟨s, hs⟩ : ∃ s : G, s • x = y := by
      have horb : MulAction.orbitRel G X y x := Quotient.exact hπy
      obtain ⟨s, rfl⟩ := horb
      exact ⟨s, rfl⟩
    refine ⟨s⁻¹, ?_⟩
    rw [inv_inv, hs]
    have hterm : 0 < g q y := by
      dsimp only [g]
      rw [hπy]
      exact mul_pos hqpos hypos
    have hfin_supp : (Function.support fun r : Q ↦ g r y).Finite := hg_lf.point_finite y
    exact lt_of_lt_of_le hterm (single_le_finsum q hfin_supp fun r ↦ hg_nonneg r y)
  let fH : X → ℝ := orbitIntegral G μG f
  have hfH_cont : Continuous fH := continuous_orbitIntegral μG hf_cont hf_supp
  have hfH_pos : ∀ x : X, 0 < fH x := fun x ↦
    orbitIntegral_pos_of_exists_pos μG hf_cont hf_nonneg hf_supp (hf_orbit_pos x)
  have hfH_inv : ∀ (s : G) (x : X), fH (s • x) = fH x := orbitIntegral_smul μG f
  let u₀ : X → ℝ := fun x ↦ f x / fH x
  refine ⟨u₀, ?_, ?_, ?_, ?_⟩
  · exact hf_cont.div hfH_cont fun x ↦ (hfH_pos x).ne'
  · exact fun x ↦ div_nonneg (hf_nonneg x) (hfH_pos x).le
  · refine hf_supp.mono ?_
    rw [tsupport, tsupport]
    refine closure_mono fun x hx ↦ ?_
    simp only [Function.mem_support, ne_eq, u₀, div_eq_zero_iff] at hx ⊢
    exact fun hfx ↦ hx (Or.inl hfx)
  · intro x
    have hrew : (fun s : G ↦ u₀ (s⁻¹ • x)) = fun s : G ↦ (fH x)⁻¹ * f (s⁻¹ • x) := by
      ext s
      simp only [u₀, hfH_inv s⁻¹ x, div_eq_inv_mul]
    rw [orbitIntegral_def, hrew, integral_const_mul]
    exact inv_mul_cancel₀ (hfH_pos x).ne'

variable (G X) in
/-- Orbit averaging `orbitIntegralLinearMap G μG : C_c(X, ℝ) →ₗ[ℝ] C_c(X / G, ℝ)` is surjective
whenever `X` is locally compact, Hausdorff, and σ-compact and `μG` is a Haar measure. -/
theorem surjective_orbitIntegralLinearMap [TopologicalSpace G] [IsTopologicalGroup G]
    [BorelSpace G] [LocallyCompactSpace X] [T2Space X] [SigmaCompactSpace X]
    [ProperSMul G X] (μG : Measure G) [μG.IsHaarMeasure] :
    Function.Surjective (orbitIntegralLinearMap (X := X) G μG) := by
  obtain ⟨u₀, hu₀⟩ := exists_isBruhatFunction G X μG
  exact fun φ ↦ ⟨hu₀.liftCompactlySupported φ, hu₀.orbitIntegralLinearMap_liftCompactlySupported φ⟩

end BruhatFunction

/-! ### Kernel Lifting ("Indentation") -/

section KernelLift

variable (G : Type*) {X : Type*} [Group G] [MulAction G X]

/-- Given a Bruhat function `u₀ : X → ℝ` and a kernel `k : (X / G) → (X / G) → ℂ`, its
indented lift to `X × X` is `K(x, y) = u₀(x) u₀(y) k(π(x), π(y))`. -/
def liftKernel (u₀ : X → ℝ)
    (k : Quotient (MulAction.orbitRel G X) → Quotient (MulAction.orbitRel G X) → ℂ)
    (x y : X) : ℂ :=
  (u₀ x : ℂ) * (u₀ y : ℂ) *
    k (Quotient.mk (MulAction.orbitRel G X) x) (Quotient.mk (MulAction.orbitRel G X) y)

variable {G}

@[simp, grind =]
theorem liftKernel_apply (u₀ : X → ℝ)
    (k : Quotient (MulAction.orbitRel G X) → Quotient (MulAction.orbitRel G X) → ℂ) (x y : X) :
    liftKernel G u₀ k x y =
      (u₀ x : ℂ) * (u₀ y : ℂ) *
        k (Quotient.mk (MulAction.orbitRel G X) x) (Quotient.mk (MulAction.orbitRel G X) y) :=
  rfl

/-- The lifted kernel of a continuous kernel by a continuous function `u₀` is continuous on
`X × X`. -/
theorem continuous_liftKernel [TopologicalSpace X] {u₀ : X → ℝ} (hu₀ : Continuous u₀)
    {k : Quotient (MulAction.orbitRel G X) → Quotient (MulAction.orbitRel G X) → ℂ}
    (hk : Continuous (Function.uncurry k)) :
    Continuous (Function.uncurry (liftKernel G u₀ k)) := by
  have h1 : Continuous fun p : X × X ↦ (u₀ p.1 : ℂ) :=
    Complex.continuous_ofReal.comp (hu₀.comp continuous_fst)
  have h2 : Continuous fun p : X × X ↦ (u₀ p.2 : ℂ) :=
    Complex.continuous_ofReal.comp (hu₀.comp continuous_snd)
  have h3 : Continuous fun p : X × X ↦
      k (Quotient.mk (MulAction.orbitRel G X) p.1)
        (Quotient.mk (MulAction.orbitRel G X) p.2) :=
    hk.comp
      ((continuous_quot_mk.comp continuous_fst).prodMk (continuous_quot_mk.comp continuous_snd))
  exact (h1.mul h2).mul h3

/-- If `u₀` has proper orbit support and `k` has compact support on `(X / G) × (X / G)`, then the
lifted kernel `liftKernel G u₀ k` has compact support on `X × X`. -/
theorem hasCompactSupport_liftKernel [TopologicalSpace G] [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [ProperSMul G X] {u₀ : X → ℝ}
    (hu₀ : HasProperOrbitSupport G u₀)
    {k : Quotient (MulAction.orbitRel G X) → Quotient (MulAction.orbitRel G X) → ℂ}
    (hk : HasCompactSupport (Function.uncurry k)) :
    HasCompactSupport (Function.uncurry (liftKernel G u₀ k)) := by
  let π : X → Quotient (MulAction.orbitRel G X) := Quotient.mk (MulAction.orbitRel G X)
  let C₁ : Set (Quotient (MulAction.orbitRel G X)) := Prod.fst '' tsupport (Function.uncurry k)
  let C₂ : Set (Quotient (MulAction.orbitRel G X)) := Prod.snd '' tsupport (Function.uncurry k)
  have hC₁ : IsCompact C₁ := hk.image continuous_fst
  have hC₂ : IsCompact C₂ := hk.image continuous_snd
  have hL₁ : IsCompact (tsupport u₀ ∩ π ⁻¹' C₁) :=
    (hasProperOrbitSupport_iff_isCompact_preimage.mp hu₀) C₁ hC₁
  have hL₂ : IsCompact (tsupport u₀ ∩ π ⁻¹' C₂) :=
    (hasProperOrbitSupport_iff_isCompact_preimage.mp hu₀) C₂ hC₂
  refine HasCompactSupport.of_support_subset_isCompact (hL₁.prod hL₂) ?_
  intro ⟨x, y⟩ hxy
  simp only [Function.mem_support, Function.uncurry_apply_pair, liftKernel_apply, ne_eq] at hxy
  have h12 : (u₀ x : ℂ) * (u₀ y : ℂ) ≠ 0 := left_ne_zero_of_mul hxy
  have hk0 : k (π x) (π y) ≠ 0 := right_ne_zero_of_mul hxy
  have hx0 : u₀ x ≠ 0 := by
    intro hx
    exact h12 (by simp [hx])
  have hy0 : u₀ y ≠ 0 := by
    intro hy
    exact h12 (by simp [hy])
  refine ⟨⟨subset_tsupport u₀ hx0, ?_⟩, ⟨subset_tsupport u₀ hy0, ?_⟩⟩
  · exact ⟨(π x, π y), subset_tsupport (Function.uncurry k) hk0, rfl⟩
  · exact ⟨(π x, π y), subset_tsupport (Function.uncurry k) hk0, rfl⟩

/-- The square-root Bruhat lift `liftKernel G (fun y ↦ Real.sqrt (u₀ y)) k` of a continuous
kernel `k` on `(X / G) × (X / G)` is continuous on `X × X`. -/
theorem IsBruhatFunction.continuous_sqrt_liftKernel [TopologicalSpace X] [MeasurableSpace G]
    {μG : Measure G} {u₀ : X → ℝ} (hu₀ : IsBruhatFunction G μG u₀)
    {k : Quotient (MulAction.orbitRel G X) → Quotient (MulAction.orbitRel G X) → ℂ}
    (hk : Continuous (Function.uncurry k)) :
    Continuous (Function.uncurry (liftKernel G (fun y ↦ Real.sqrt (u₀ y)) k)) :=
  continuous_liftKernel hu₀.continuous_sqrt hk

/-- If `k` has compact support on `(X / G) × (X / G)`, then its square-root Bruhat lift
`liftKernel G (fun y ↦ Real.sqrt (u₀ y)) k` has compact support on `X × X`. -/
theorem IsBruhatFunction.hasCompactSupport_sqrt_liftKernel [TopologicalSpace G] [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [ProperSMul G X] [MeasurableSpace G]
    {μG : Measure G} {u₀ : X → ℝ} (hu₀ : IsBruhatFunction G μG u₀)
    {k : Quotient (MulAction.orbitRel G X) → Quotient (MulAction.orbitRel G X) → ℂ}
    (hk : HasCompactSupport (Function.uncurry k)) :
    HasCompactSupport (Function.uncurry (liftKernel G (fun y ↦ Real.sqrt (u₀ y)) k)) :=
  hasCompactSupport_liftKernel hu₀.hasProperOrbitSupport_sqrt hk

/-- Double orbit integration of a lifted kernel recovers the base kernel on `(X / G) × (X / G)`. -/
theorem IsBruhatFunction.integral_integral_liftKernel [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [ProperSMul G X]
    {μG : Measure G} [IsFiniteMeasureOnCompacts μG] {u₀ : X → ℝ}
    (hu₀ : IsBruhatFunction G μG u₀)
    (k : Quotient (MulAction.orbitRel G X) → Quotient (MulAction.orbitRel G X) → ℂ) (x y : X) :
    ∫ g₁ : G, (∫ g₂ : G, liftKernel G u₀ k (g₁⁻¹ • x) (g₂⁻¹ • y) ∂μG) ∂μG =
      k (Quotient.mk (MulAction.orbitRel G X) x) (Quotient.mk (MulAction.orbitRel G X) y) := by
  have hinner : ∀ g₁ : G,
      ∫ g₂ : G, liftKernel G u₀ k (g₁⁻¹ • x) (g₂⁻¹ • y) ∂μG =
        (u₀ (g₁⁻¹ • x) : ℂ) *
          k (Quotient.mk (MulAction.orbitRel G X) (g₁⁻¹ • x))
            (Quotient.mk (MulAction.orbitRel G X) y) := by
    intro g₁
    have hrew : (fun g₂ : G ↦ liftKernel G u₀ k (g₁⁻¹ • x) (g₂⁻¹ • y)) =
        fun g₂ : G ↦ (u₀ (g₁⁻¹ • x) : ℂ) *
          ((u₀ (g₂⁻¹ • y) : ℂ) *
            k (Quotient.mk (MulAction.orbitRel G X) (g₁⁻¹ • x))
              (Quotient.mk (MulAction.orbitRel G X) (g₂⁻¹ • y))) := by
      ext g₂
      simp [liftKernel_apply, mul_assoc]
    rw [hrew, integral_const_mul]
    congr 1
    exact (hu₀.orbitIntegral_mul_comp_quotient_complex
      (fun q ↦ k (Quotient.mk (MulAction.orbitRel G X) (g₁⁻¹ • x)) q) y).2
  simp_rw [hinner]
  exact (hu₀.orbitIntegral_mul_comp_quotient_complex
    (fun q ↦ k q (Quotient.mk (MulAction.orbitRel G X) y)) x).2

end KernelLift

end ProperSMul

/-! ### Closed-Subgroup Specialization for Locally Compact Abelian Groups -/

namespace QuotientGroup

section SubgroupBruhat

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- For a subgroup `H` of an abelian topological group `G`, the orbit quotient `G / H` for the left
multiplication action of `H` is canonically homeomorphic to the quotient group `G ⧸ H`. -/
def orbitQuotientHomeomorph (H : Subgroup G) :
    Quotient (MulAction.orbitRel H G) ≃ₜ G ⧸ H where
  toFun := Quotient.lift (QuotientGroup.mk : G → G ⧸ H) fun x y ⟨h, hh⟩ ↦ by
    dsimp only at hh
    rw [← hh]
    change (QuotientGroup.mk ((h : G) * y) : G ⧸ H) = QuotientGroup.mk y
    rw [mul_comm]
    exact QuotientGroup.mk_mul_of_mem y h.2
  invFun := Quotient.lift (Quotient.mk (MulAction.orbitRel H G)) fun x y hxy ↦ by
    have hmem : x⁻¹ * y ∈ H := (QuotientGroup.leftRel_apply (s := H)).mp hxy
    refine Quotient.sound ⟨⟨(x⁻¹ * y)⁻¹, H.inv_mem hmem⟩, ?_⟩
    change (x⁻¹ * y)⁻¹ * y = x
    rw [mul_inv_rev, inv_inv, mul_comm y⁻¹ x, mul_assoc, inv_mul_cancel, mul_one]
  left_inv q := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    rfl
  right_inv q := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rfl
  continuous_toFun := continuous_quot_lift _ QuotientGroup.continuous_mk
  continuous_invFun := continuous_quot_lift _ continuous_quot_mk

omit [IsTopologicalGroup G] in
@[simp, grind =]
theorem orbitQuotientHomeomorph_mk (H : Subgroup G) (x : G) :
    orbitQuotientHomeomorph H (Quotient.mk (MulAction.orbitRel H G) x) =
      (QuotientGroup.mk x : G ⧸ H) :=
  rfl

omit [IsTopologicalGroup G] in
@[simp, grind =]
theorem orbitQuotientHomeomorph_symm_mk (H : Subgroup G) (x : G) :
    (orbitQuotientHomeomorph H).symm (QuotientGroup.mk x : G ⧸ H) =
      Quotient.mk (MulAction.orbitRel H G) x :=
  rfl

/-- Real-valued Bruhat function for a closed subgroup `H` of a locally compact Hausdorff σ-compact
abelian group `G` equipped with a Haar measure `μH` on `H`. -/
theorem exists_bruhatFunction_real [LocallyCompactSpace G] [T2Space G] [SigmaCompactSpace G]
    (H : Subgroup G) [IsClosed (H : Set G)] [MeasurableSpace H] [BorelSpace H]
    (μH : Measure H) [μH.IsHaarMeasure] :
    ∃ u₀ : G → ℝ,
      Continuous u₀ ∧
      (∀ x : G, 0 ≤ u₀ x) ∧
      (∀ K : Set G, IsCompact K →
        IsCompact (tsupport u₀ ∩
          (QuotientGroup.mk : G → G ⧸ H) ⁻¹' ((QuotientGroup.mk : G → G ⧸ H) '' K))) ∧
      (∀ x : G, Integrable (fun h : H ↦ u₀ ((h : G)⁻¹ * x)) μH) ∧
      (∀ x : G, ∫ h : H, u₀ ((h : G)⁻¹ * x) ∂μH = 1) ∧
      (∀ (u : C(G ⧸ H, ℝ)) (x : G),
        Integrable (fun h : H ↦ u₀ ((h : G)⁻¹ * x) * u (QuotientGroup.mk ((h : G)⁻¹ * x))) μH ∧
        ∫ h : H, u₀ ((h : G)⁻¹ * x) * u (QuotientGroup.mk ((h : G)⁻¹ * x)) ∂μH =
          u (QuotientGroup.mk x)) := by
  obtain ⟨u₀, hu₀⟩ := ProperSMul.exists_isBruhatFunction H G μH
  refine ⟨u₀, hu₀.continuous, hu₀.nonneg, ?_, ?_, ?_, ?_⟩
  · intro K hK
    have hpre : (QuotientGroup.mk : G → G ⧸ H) ⁻¹' ((QuotientGroup.mk : G → G ⧸ H) '' K) =
        Quotient.mk (MulAction.orbitRel H G) ⁻¹' (Quotient.mk (MulAction.orbitRel H G) '' K) := by
      ext y
      simp only [mem_preimage, mem_image]
      constructor
      · rintro ⟨z, hz, hzy⟩
        exact ⟨z, hz, (orbitQuotientHomeomorph H).injective hzy⟩
      · rintro ⟨z, hz, hzy⟩
        exact ⟨z, hz, congrArg (orbitQuotientHomeomorph H) hzy⟩
    rw [hpre]
    exact hu₀.hasProperOrbitSupport K hK
  · intro x
    simpa [Subgroup.smul_def] using hu₀.integrable_smul_inv x
  · intro x
    simpa [ProperSMul.orbitIntegral_def, Subgroup.smul_def] using hu₀.orbitIntegral_eq_one x
  · intro u x
    have h := hu₀.orbitIntegral_smul_comp_quotient (u ∘ orbitQuotientHomeomorph H) x
    simpa [Subgroup.smul_def, smul_eq_mul, Function.comp_def] using h

/-- Complex-valued real-nonnegative Bruhat function for a closed subgroup `H` of a locally compact
Hausdorff σ-compact abelian group `G` equipped with a Haar measure `μH` on `H`. -/
theorem exists_bruhatFunction_complex [LocallyCompactSpace G] [T2Space G] [SigmaCompactSpace G]
    (H : Subgroup G) [IsClosed (H : Set G)] [MeasurableSpace H] [BorelSpace H]
    (μH : Measure H) [μH.IsHaarMeasure] :
    ∃ u₀ : G → ℂ,
      Continuous u₀ ∧
      (∀ x : G, (u₀ x).im = 0) ∧
      (∀ x : G, 0 ≤ (u₀ x).re) ∧
      (∀ K : Set G, IsCompact K →
        IsCompact (tsupport u₀ ∩
          (QuotientGroup.mk : G → G ⧸ H) ⁻¹' ((QuotientGroup.mk : G → G ⧸ H) '' K))) ∧
      (∀ x : G, Integrable (fun h : H ↦ u₀ ((h : G)⁻¹ * x)) μH) ∧
      (∀ x : G, ∫ h : H, u₀ ((h : G)⁻¹ * x) ∂μH = 1) ∧
      (∀ (u : C(G ⧸ H, ℂ)) (x : G),
        Integrable (fun h : H ↦ u₀ ((h : G)⁻¹ * x) * u (QuotientGroup.mk ((h : G)⁻¹ * x))) μH ∧
        ∫ h : H, u₀ ((h : G)⁻¹ * x) * u (QuotientGroup.mk ((h : G)⁻¹ * x)) ∂μH =
          u (QuotientGroup.mk x)) := by
  obtain ⟨u₀, hu₀⟩ := ProperSMul.exists_isBruhatFunction H G μH
  refine ⟨fun x ↦ (u₀ x : ℂ), Complex.continuous_ofReal.comp hu₀.continuous,
    fun x ↦ Complex.ofReal_im (u₀ x), fun x ↦ by simpa using hu₀.nonneg x, ?_, ?_, ?_, ?_⟩
  · intro K hK
    have hpre : (QuotientGroup.mk : G → G ⧸ H) ⁻¹' ((QuotientGroup.mk : G → G ⧸ H) '' K) =
        Quotient.mk (MulAction.orbitRel H G) ⁻¹' (Quotient.mk (MulAction.orbitRel H G) '' K) := by
      ext y
      simp only [mem_preimage, mem_image]
      constructor
      · rintro ⟨z, hz, hzy⟩
        exact ⟨z, hz, (orbitQuotientHomeomorph H).injective hzy⟩
      · rintro ⟨z, hz, hzy⟩
        exact ⟨z, hz, congrArg (orbitQuotientHomeomorph H) hzy⟩
    rw [hpre]
    exact hu₀.hasProperOrbitSupport.comp_ofReal K hK
  · intro x
    have h := (hu₀.orbitIntegral_mul_comp_quotient_complex (fun _ ↦ (1 : ℂ)) x).1
    simpa [Subgroup.smul_def, mul_one] using h
  · intro x
    have h := hu₀.orbitIntegral_mul_comp_quotient_complex (fun _ ↦ (1 : ℂ)) x
    simpa [Subgroup.smul_def, mul_one] using h.2
  · intro u x
    have h := hu₀.orbitIntegral_mul_comp_quotient_complex (u ∘ orbitQuotientHomeomorph H) x
    simpa [Subgroup.smul_def, Function.comp_def] using h

end SubgroupBruhat

end QuotientGroup
