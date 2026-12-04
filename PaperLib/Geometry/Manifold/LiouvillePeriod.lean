module

public import PaperLib.Geometry.Manifold.CommutingFlows
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Topology.Instances.AddCircle.Real
public import TauCeti.Geometry.Manifold.Algebra.Quotient
public import TauCeti.Geometry.Manifold.RegularValue

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Algebra.Module.ZLattice.Basic
import TauCeti.Algebra.Module.ZLattice.Cylinder
import TauCeti.Algebra.Module.ZLattice.Quotient
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.LocalInjectivity
import TauCeti.Geometry.Manifold.RegularValue.Section
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.LinearAlgebra.LinearIndependent.Coprod
import TauCeti.Topology.Algebra.Module.CompactQuotient
import TauCeti.Topology.Compactness.Compact

/-!
# Orbit–Stabilizer Tori and Smooth Period Continuation for Commuting Flows

On a finite-dimensional Hausdorff boundaryless smooth manifold `M`, consider a smooth map
`F : M → κ → ℝ` and a finite family `Y : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯` of
pairwise Lie-commuting smooth vector fields tangent to the fibers of `F` (`dF(Y_i) = 0`), with
`|ι| + |κ| = dim M`.

This module develops the topological orbit–stabilizer classification of regular connected level
components and the smooth continuation of period lattices along local sections:

1. **Orbit–stabilizer identification of a regular connected component**:
   Sweeping a local section `s` through `x` is a local diffeomorphism
   (`Manifold.isLocalDiffeomorphAt_commutingFlowAction_section`). When every point of
   `L = connectedComponentIn (F ⁻¹' {F x}) x` is regular with linearly independent `Y_i`, the
   commuting flow action is transitive on `L`, its stabilizer `Λ` is discrete, `(ι → ℝ) ⧸ Λ`
   embeds smoothly onto `L` (`Manifold.isSmoothEmbedding_ofQuotientCommutingFlowStabilizer`), and
   when `L` is compact, `Λ` is a full lattice so `L ≃ₜ (ℝ / ℤ)^ι`
   (`Manifold.nonempty_homeomorph_unitAddTorus`).
2. **Smooth period continuation along a local section**:
   Along a smooth local section `s` near `F x`, stabilizers of `s c` are uniformly discrete,
   periods continue uniquely to smooth functions `p i c`, and a `ℤ`-basis of the stabilizer of `x`
   continues to smooth linearly independent generators of `commutingFlowStabilizer (s c)` near `F x`
   (`Manifold.exists_commutingFlowStabilizer_section_eq_closure_of_isCompact`).

## Source correspondence

- V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Springer, 1989, §§49–50.
- O. I. Bogoyavlenskij, *Extended integrability and bi-hamiltonian systems*, Comm. Math. Phys. 196
  (1998), 19–51.
-/

public section

noncomputable section

open Function Set Filter Module TauCeti
open scoped ContDiff Manifold Topology

namespace Manifold

section

variable {E H M κ ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  [Fintype κ] [Fintype ι] {F : M → κ → ℝ} (hF : ContMDiff I 𝓘(ℝ, κ → ℝ) ∞ F)
  {Y : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
  (hcomm : ∀ i j, (LieAlgebroid.tangent I M).bracket (Y i) (Y j) = 0)
  (hc : ∀ i, IsCompleteVectorField (Y i))

include hF hcomm hc

/-- **Sweeping a local section by commuting flows is a local diffeomorphism.** Let `s` be a smooth
local section of `F` through `x` on an open set `t ⊆ κ → ℝ`. If `x` is a regular point of `F`,
the vectors `Y i x` are linearly independent and tangent to the fibers of `F`, and
`|ι| + |κ| = dim M`, then `(v, c) ↦ v • s c` is a local diffeomorphism at `(0, F x)`. -/
theorem isLocalDiffeomorphAt_commutingFlowAction_section
    (hdim : Fintype.card ι + Fintype.card κ = finrank ℝ E)
    (hFY : ∀ i y, mfderiv I 𝓘(ℝ, κ → ℝ) F y (Y i y) = 0)
    {x : M} (hli : LinearIndependent ℝ fun i ↦ Y i x)
    {t : Set (κ → ℝ)} (ht : IsOpen t) (hxt : F x ∈ t)
    {s : (κ → ℝ) → M} (hsx : s (F x) = x) (hs : ContMDiffOn 𝓘(ℝ, κ → ℝ) I ∞ s t)
    (hFs : ∀ c ∈ t, F (s c) = c) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, κ → ℝ)) I ∞
      (fun p : (ι → ℝ) × (κ → ℝ) ↦ (commutingFlowAction hcomm hc p.1).toMul (s p.2))
      (0, F x) := by
  classical
  set P : (ι → ℝ) × (κ → ℝ) → M :=
    fun p ↦ (commutingFlowAction hcomm hc p.1).toMul (s p.2) with hP
  have hPs : ContMDiffOn (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, κ → ℝ)) I ∞ P (univ ×ˢ t) :=
    (contMDiff_commutingFlowAction_uncurry hcomm hc).comp_contMDiffOn
      (contMDiffOn_fst.prodMk (hs.comp contMDiffOn_snd fun (_ : (ι → ℝ) × (κ → ℝ)) hp ↦
        (mem_prod.1 hp).2))
  have hopen : IsOpen (univ ×ˢ t : Set ((ι → ℝ) × (κ → ℝ))) := isOpen_univ.prod ht
  have hmem : ((0 : ι → ℝ), F x) ∈ univ ×ˢ t := ⟨mem_univ _, hxt⟩
  have hPd : MDifferentiableAt (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, κ → ℝ)) I P (0, F x) :=
    (hPs.contMDiffAt (hopen.mem_nhds hmem)).mdifferentiableAt (by simp)
  have hsd : MDifferentiableAt 𝓘(ℝ, κ → ℝ) I s (F x) :=
    (hs.contMDiffAt (ht.mem_nhds hxt)).mdifferentiableAt (by simp)
  set x' := P (0, F x) with hx'
  have hx'x : x' = x := by simp only [hx', hP, commutingFlowAction_zero_apply, hsx]
  have hFd : MDifferentiableAt I 𝓘(ℝ, κ → ℝ) F x' := hF.mdifferentiableAt (by simp)
  let S : (κ → ℝ) →L[ℝ] E := mfderiv 𝓘(ℝ, κ → ℝ) I s (F x)
  let dF : E →L[ℝ] (κ → ℝ) := mfderiv I 𝓘(ℝ, κ → ℝ) F x'
  have hdFs (b : κ → ℝ) : dF (S b) = b := by
    have hid : F ∘ s =ᶠ[𝓝 (F x)] id :=
      eventually_of_mem (ht.mem_nhds hxt) fun c hc ↦ hFs c hc
    have hm : mfderiv 𝓘(ℝ, κ → ℝ) 𝓘(ℝ, κ → ℝ) (F ∘ s) (F x) =
        mfderiv 𝓘(ℝ, κ → ℝ) 𝓘(ℝ, κ → ℝ) id (F x) := hid.mfderiv_eq
    have := congrArg (· b) hm
    rw [mfderiv_comp_apply_of_eq (F x) hFd hsd (hsx.trans hx'x.symm) b, mfderiv_id] at this
    exact this
  let X : ι → E := fun i ↦ Y i x'
  have hli' : LinearIndependent ℝ X := by dsimp [X]; rw [hx'x]; exact hli
  let L : (ι → ℝ) × (κ → ℝ) →L[ℝ] E := mfderiv (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, κ → ℝ)) I P (0, F x)
  have hL (a : ι → ℝ) (b : κ → ℝ) : L (a, b) = ∑ i, a i • X i + S b := by
    have hA : (mfderiv 𝓘(ℝ, ι → ℝ) I (fun z ↦ P (z, F x)) 0 : (ι → ℝ) →L[ℝ] E) a =
        ∑ i, a i • X i := by
      have h1 := mfderiv_commutingFlowAction_apply hcomm hc (s (F x)) 0 a
      exact h1.trans (Finset.sum_congr rfl fun i _ ↦ rfl)
    have hB : (mfderiv 𝓘(ℝ, κ → ℝ) I (fun z ↦ P (0, z)) (F x) : (κ → ℝ) →L[ℝ] E) b = S b :=
      congrArg (fun g : (κ → ℝ) → M ↦ (mfderiv 𝓘(ℝ, κ → ℝ) I g (F x) : (κ → ℝ) →L[ℝ] E) b)
        (funext fun z ↦ commutingFlowAction_zero_apply hcomm hc (s z))
    rw [← hA, ← hB]
    exact mfderiv_prod_eq_add_apply (v := ((a, b) : (ι → ℝ) × (κ → ℝ))) hPd
  have hinj : Injective L := by
    have hLeq : L.toLinearMap = (Fintype.linearCombination ℝ X).coprod S.toLinearMap :=
      LinearMap.ext fun ⟨a, b⟩ ↦ by
        simp only [ContinuousLinearMap.coe_coe, hL, LinearMap.coprod_apply,
          Fintype.linearCombination_apply]
    have hinj' := LinearMap.injective_coprod_linearCombination hli' dF.toLinearMap
      (fun i ↦ hFY i x') hdFs (S := S.toLinearMap)
    have h2 : Injective L.toLinearMap := by rw [hLeq]; exact hinj'
    exact h2
  have hfin : finrank ℝ ((ι → ℝ) × (κ → ℝ)) = finrank ℝ E := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, hdim]
  exact isLocalDiffeomorphAt_of_injective_mfderiv hPs hopen hmem
    BoundarylessManifold.isInteriorPoint (by simp) hinj hfin

/-- **Small vectors in `ι → ℝ` reach every nearby point on a regular level.** -/
theorem eventually_exists_commutingFlowAction_apply_eq
    (hdim : Fintype.card ι + Fintype.card κ = finrank ℝ E)
    (hFY : ∀ i y, mfderiv I 𝓘(ℝ, κ → ℝ) F y (Y i y) = 0)
    {x : M} (hx : IsRegularPoint I 𝓘(ℝ, κ → ℝ) F x)
    (hli : LinearIndependent ℝ fun i ↦ Y i x)
    {V : Set (ι → ℝ)} (hV : V ∈ 𝓝 0) :
    ∀ᶠ y in 𝓝 x, F y = F x → ∃ v ∈ V, (commutingFlowAction hcomm hc v).toMul x = y := by
  obtain ⟨t, ht, hxt, s, hsx, hs, hFs⟩ :=
    hx.exists_contMDiffOn_section hF.contMDiffOn isOpen_univ (mem_univ x) (by simp)
  have hL := isLocalDiffeomorphAt_commutingFlowAction_section hF hcomm hc hdim hFY hli
    ht hxt hsx hs hFs
  set P : (ι → ℝ) × (κ → ℝ) → M :=
    fun p ↦ (commutingFlowAction hcomm hc p.1).toMul (s p.2) with hP
  have hPx : P (0, F x) = x := by simp only [hP, commutingFlowAction_zero_apply, hsx]
  set g := hL.localInverse
  have hg0 : g (P (0, F x)) = (0, F x) := hL.localInverse_left_inv hL.localInverse_mem_target
  have hcont : Tendsto g (𝓝 x) (𝓝 (0, F x)) := by
    have := hL.continuousAt_localInverse
    rwa [ContinuousAt, hg0, hPx] at this
  have hsrc : g.source ∈ 𝓝 x :=
    hPx ▸ hL.localInverse_open_source.mem_nhds hL.localInverse_mem_source
  filter_upwards [hcont (prod_mem_nhds hV (ht.mem_nhds hxt)), hsrc] with y hy hys hFy
  have hPy : P (g y) = y := hL.localInverse_right_inv hys
  have hF2 : F y = (g y).2 := by
    calc F y = F (P (g y)) := by rw [hPy]
      _ = (g y).2 := by
        simp only [hP]
        rw [apply_commutingFlowAction_of_mfderiv_eq_zero hcomm hc (hF.of_le (by simp)) hFY,
          hFs _ hy.2]
  refine ⟨(g y).1, hy.1, ?_⟩
  calc (commutingFlowAction hcomm hc (g y).1).toMul x = P (g y) := by
        simp only [hP]
        rw [← hF2, hFy, hsx]
    _ = y := hPy

/-- **The commuting flow action preserves connected components of level sets of `F`.** -/
theorem commutingFlowAction_apply_mem_connectedComponentIn
    (hFY : ∀ i y, mfderiv I 𝓘(ℝ, κ → ℝ) F y (Y i y) = 0) (x : M) (v : ι → ℝ) :
    (commutingFlowAction hcomm hc v).toMul x ∈ connectedComponentIn (F ⁻¹' {F x}) x :=
  (isPreconnected_range (continuous_commutingFlowAction_apply hcomm hc x))
    |>.subset_connectedComponentIn
    ⟨0, by simp⟩
    (by
      rintro _ ⟨w, rfl⟩
      exact apply_commutingFlowAction_of_mfderiv_eq_zero hcomm hc (hF.of_le (by simp)) hFY w x)
    ⟨v, rfl⟩

/-- **Transitivity of commuting flows on a regular connected level component.** -/
theorem exists_commutingFlowAction_apply_eq
    (hdim : Fintype.card ι + Fintype.card κ = finrank ℝ E)
    (hFY : ∀ i y, mfderiv I 𝓘(ℝ, κ → ℝ) F y (Y i y) = 0) {x : M}
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, κ → ℝ) F y)
    (hli : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, LinearIndependent ℝ fun i ↦ Y i y)
    {y : M} (hy : y ∈ connectedComponentIn (F ⁻¹' {F x}) x) :
    ∃ v, (commutingFlowAction hcomm hc v).toMul x = y := by
  set C := connectedComponentIn (F ⁻¹' {F x}) x
  set O := range fun v ↦ (commutingFlowAction hcomm hc v).toMul x
  have hFC {z : M} (hz : z ∈ C) : F z = F x := connectedComponentIn_subset _ _ hz
  have hloc {z : M} (hz : z ∈ C) : ∀ᶠ y' in 𝓝 z, F y' = F x →
      ∃ v, (commutingFlowAction hcomm hc v).toMul z = y' := by
    filter_upwards [eventually_exists_commutingFlowAction_apply_eq hF hcomm hc hdim hFY
      (hreg z hz) (hli z hz) univ_mem] with y' hy' hFy'
    obtain ⟨v, -, hv⟩ := hy' (hFy'.trans (hFC hz).symm)
    exact ⟨v, hv⟩
  have hu : IsOpen {z | ∀ᶠ y' in 𝓝 z, F y' = F x → y' ∈ O} := isOpen_setOfPred_eventually_nhds
  have hv : IsOpen {z | ∀ᶠ y' in 𝓝 z, F y' = F x → y' ∉ O} := isOpen_setOfPred_eventually_nhds
  have hcover : C ⊆ {z | ∀ᶠ y' in 𝓝 z, F y' = F x → y' ∈ O} ∪
      {z | ∀ᶠ y' in 𝓝 z, F y' = F x → y' ∉ O} := by
    intro z hz
    by_cases hzO : z ∈ O
    · obtain ⟨w, rfl⟩ := hzO
      refine Or.inl ((hloc hz).mono fun y' hy' hFy' ↦ ?_)
      obtain ⟨v, rfl⟩ := hy' hFy'
      exact ⟨v + w, commutingFlowAction_add_apply hcomm hc v w x⟩
    · refine Or.inr ((hloc hz).mono fun y' hy' hFy' ⟨w, hw⟩ ↦ hzO ?_)
      obtain ⟨v, rfl⟩ := hy' hFy'
      refine ⟨-v + w, ?_⟩
      dsimp only at hw ⊢
      rw [commutingFlowAction_add_apply hcomm hc, hw, commutingFlowAction_neg_apply_apply]
  have hdisj : C ∩ ({z | ∀ᶠ y' in 𝓝 z, F y' = F x → y' ∈ O} ∩
      {z | ∀ᶠ y' in 𝓝 z, F y' = F x → y' ∉ O}) = ∅ := by
    refine eq_empty_of_forall_notMem fun z ⟨hz, h₁, h₂⟩ ↦ ?_
    exact h₂.self_of_nhds (hFC hz) (h₁.self_of_nhds (hFC hz))
  have hxO : x ∈ O := ⟨0, commutingFlowAction_zero_apply hcomm hc x⟩
  have hxC : x ∈ C := mem_connectedComponentIn rfl
  rcases isPreconnected_iff_subset_of_disjoint.1 isPreconnected_connectedComponentIn _ _ hu hv
    hcover hdisj with h | h
  · exact (h hy).self_of_nhds (hFC hy)
  · exact ((h hxC).self_of_nhds rfl hxO).elim

/-- **The orbit of `x` under `commutingFlowAction` equals its regular connected component.** -/
theorem range_commutingFlowAction_apply
    (hdim : Fintype.card ι + Fintype.card κ = finrank ℝ E)
    (hFY : ∀ i y, mfderiv I 𝓘(ℝ, κ → ℝ) F y (Y i y) = 0) {x : M}
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, κ → ℝ) F y)
    (hli : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, LinearIndependent ℝ fun i ↦ Y i y) :
    range (fun v ↦ (commutingFlowAction hcomm hc v).toMul x) =
      connectedComponentIn (F ⁻¹' {F x}) x := by
  refine subset_antisymm ?_ fun y hy ↦
    exists_commutingFlowAction_apply_eq hF hcomm hc hdim hFY hreg hli hy
  rintro _ ⟨v, rfl⟩
  exact commutingFlowAction_apply_mem_connectedComponentIn hF hcomm hc hFY x v

omit hF in
/-- **The orbit map has injective derivative wherever the `Y i` are linearly independent.** -/
theorem injective_mfderiv_commutingFlowAction_apply {x : M} {v : ι → ℝ}
    (hli : LinearIndependent ℝ fun i ↦ Y i ((commutingFlowAction hcomm hc v).toMul x)) :
    Injective
      (mfderiv 𝓘(ℝ, ι → ℝ) I (fun v ↦ (commutingFlowAction hcomm hc v).toMul x) v) :=
  (injective_iff_map_eq_zero _).2 fun w hw ↦ funext <| Fintype.linearIndependent_iff.1 hli w <|
    (mfderiv_commutingFlowAction_apply hcomm hc x v w).symm.trans hw

omit hF in
/-- **Local injectivity near `0` of the orbit map when `Y i x` are linearly independent.** -/
theorem eventually_eq_zero_of_commutingFlowAction_apply_eq {x : M}
    (hli : LinearIndependent ℝ fun i ↦ Y i x) :
    ∀ᶠ v in 𝓝 (0 : ι → ℝ), (commutingFlowAction hcomm hc v).toMul x = x → v = 0 := by
  set o : (ι → ℝ) → M := fun v ↦ (commutingFlowAction hcomm hc v).toMul x with ho
  have ho0 : o 0 = x := commutingFlowAction_zero_apply hcomm hc x
  have hli0 : LinearIndependent ℝ fun i ↦ Y i (o 0) := ho0 ▸ hli
  have hinj : Injective (mfderiv 𝓘(ℝ, ι → ℝ) I o 0) :=
    injective_mfderiv_commutingFlowAction_apply hcomm hc hli0
  have hoc : ContMDiffAt 𝓘(ℝ, ι → ℝ) I ∞ o 0 :=
    contMDiff_commutingFlowAction_apply hcomm hc x 0
  obtain ⟨t, ht, hinjt⟩ := hoc.exists_mem_nhds_injOn (by simp) hinj
  filter_upwards [ht] with v hv hvx
  exact hinjt hv (mem_of_mem_nhds ht) (hvx.trans ho0.symm)

omit hF in
/-- **Discreteness of the commuting flow stabilizer** when `Y i x` are linearly independent. -/
theorem discreteTopology_commutingFlowStabilizer {x : M}
    (hli : LinearIndependent ℝ fun i ↦ Y i x) :
    DiscreteTopology (commutingFlowStabilizer hcomm hc x) := by
  obtain ⟨U, hU, hUo, hU0⟩ := eventually_nhds_iff.1
    (eventually_eq_zero_of_commutingFlowAction_apply_eq hcomm hc hli)
  refine discreteTopology_of_isOpen_singleton_zero (isOpen_induced_iff.2 ⟨U, hUo, ?_⟩)
  ext ⟨v, hv⟩
  simp only [mem_preimage, mem_singleton_iff, AddSubgroup.mk_eq_zero]
  exact ⟨fun h ↦ hU v h ((mem_commutingFlowStabilizer hcomm hc).1 hv), fun h ↦ h ▸ hU0⟩

private theorem isOpenMap_commutingFlowAction_apply
    (hdim : Fintype.card ι + Fintype.card κ = finrank ℝ E)
    (hFY : ∀ i y, mfderiv I 𝓘(ℝ, κ → ℝ) F y (Y i y) = 0) {x : M}
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, κ → ℝ) F y)
    (hli : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, LinearIndependent ℝ fun i ↦ Y i y) :
    IsOpenMap fun v : ι → ℝ ↦ (⟨(commutingFlowAction hcomm hc v).toMul x,
      commutingFlowAction_apply_mem_connectedComponentIn hF hcomm hc hFY x v⟩ :
        connectedComponentIn (F ⁻¹' {F x}) x) := by
  intro W hW
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨v, hvW, rfl⟩
  set z := (commutingFlowAction hcomm hc v).toMul x
  have hzC := commutingFlowAction_apply_mem_connectedComponentIn hF hcomm hc hFY x v
  have hFC {y : M} (hy : y ∈ connectedComponentIn (F ⁻¹' {F x}) x) : F y = F x :=
    connectedComponentIn_subset _ _ hy
  have hV : (· + v) ⁻¹' W ∈ 𝓝 (0 : ι → ℝ) :=
    (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
      (by simpa using hW.mem_nhds hvW)
  rw [mem_nhds_subtype]
  refine ⟨_, eventually_exists_commutingFlowAction_apply_eq hF hcomm hc hdim hFY (hreg z hzC)
    (hli z hzC) hV, fun ⟨y, hyC⟩ hy ↦ ?_⟩
  obtain ⟨u, hu, huy⟩ := hy ((hFC hyC).trans (hFC hzC).symm)
  refine ⟨u + v, hu, Subtype.ext ?_⟩
  dsimp only
  rw [commutingFlowAction_add_apply hcomm hc]
  exact huy

/-- **Quotient homeomorphism for a regular connected component.** `(ι → ℝ) ⧸ Λ` is homeomorphic to
`connectedComponentIn (F ⁻¹' {F x}) x` via the orbit map. -/
def quotientCommutingFlowStabilizerHomeomorph
    (hdim : Fintype.card ι + Fintype.card κ = finrank ℝ E)
    (hFY : ∀ i y, mfderiv I 𝓘(ℝ, κ → ℝ) F y (Y i y) = 0) {x : M}
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, κ → ℝ) F y)
    (hli : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, LinearIndependent ℝ fun i ↦ Y i y) :
    (ι → ℝ) ⧸ commutingFlowStabilizer hcomm hc x ≃ₜ connectedComponentIn (F ⁻¹' {F x}) x :=
  let f : (ι → ℝ) → connectedComponentIn (F ⁻¹' {F x}) x := fun v ↦
    ⟨(commutingFlowAction hcomm hc v).toMul x,
      commutingFlowAction_apply_mem_connectedComponentIn hF hcomm hc hFY x v⟩
  let q : (ι → ℝ) ⧸ commutingFlowStabilizer hcomm hc x →
      connectedComponentIn (F ⁻¹' {F x}) x :=
    Quotient.lift f fun _ _ hvw ↦ Subtype.ext <|
      (commutingFlowAction_apply_eq_iff hcomm hc).2 (QuotientAddGroup.eq.1 (Quotient.sound hvw))
  have hbij : Bijective q :=
    ⟨Quotient.ind₂ fun _ _ h ↦ QuotientAddGroup.eq.2
        ((commutingFlowAction_apply_eq_iff hcomm hc).1 (congrArg Subtype.val h)),
      fun ⟨_, hy⟩ ↦
        let ⟨v, hv⟩ := exists_commutingFlowAction_apply_eq hF hcomm hc hdim hFY hreg hli hy
        ⟨QuotientAddGroup.mk v, Subtype.ext hv⟩⟩
  let e : (ι → ℝ) ⧸ commutingFlowStabilizer hcomm hc x ≃
      connectedComponentIn (F ⁻¹' {F x}) x := Equiv.ofBijective q hbij
  have he : e ∘ QuotientAddGroup.mk = f := rfl
  e.toHomeomorphOfContinuousOpen
    ((QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 <| he ▸
      (continuous_commutingFlowAction_apply hcomm hc x).subtype_mk _)
    (IsOpenMap.of_comp QuotientAddGroup.continuous_mk QuotientAddGroup.mk_surjective <|
      he ▸ isOpenMap_commutingFlowAction_apply hF hcomm hc hdim hFY hreg hli)

/-- Pointwise action of `quotientCommutingFlowStabilizerHomeomorph` on coset representatives. -/
@[simp]
theorem coe_quotientCommutingFlowStabilizerHomeomorph_mk
    (hdim : Fintype.card ι + Fintype.card κ = finrank ℝ E)
    (hFY : ∀ i y, mfderiv I 𝓘(ℝ, κ → ℝ) F y (Y i y) = 0) {x : M}
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, κ → ℝ) F y)
    (hli : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, LinearIndependent ℝ fun i ↦ Y i y)
    (v : ι → ℝ) :
    (quotientCommutingFlowStabilizerHomeomorph hF hcomm hc hdim hFY hreg hli v : M) =
      (commutingFlowAction hcomm hc v).toMul x := by
  rfl

/-- **Smooth embedding of `(ι → ℝ) ⧸ Λ` onto a regular connected component.** -/
theorem isSmoothEmbedding_ofQuotientCommutingFlowStabilizer
    (hdim : Fintype.card ι + Fintype.card κ = finrank ℝ E)
    (hFY : ∀ i y, mfderiv I 𝓘(ℝ, κ → ℝ) F y (Y i y) = 0) {x : M}
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, κ → ℝ) F y)
    (hli : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, LinearIndependent ℝ fun i ↦ Y i y) :
    have : DiscreteTopology (commutingFlowStabilizer hcomm hc x) :=
      discreteTopology_commutingFlowStabilizer hcomm hc
        (hli x (mem_connectedComponentIn rfl))
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ι → ℝ) I ∞
      (Subtype.val ∘ quotientCommutingFlowStabilizerHomeomorph hF hcomm hc hdim hFY hreg hli) := by
  have hdisc : DiscreteTopology (commutingFlowStabilizer hcomm hc x) :=
    discreteTopology_commutingFlowStabilizer hcomm hc (hli x (mem_connectedComponentIn rfl))
  let φ := quotientCommutingFlowStabilizerHomeomorph hF hcomm hc hdim hFY hreg hli
  have hemb : Topology.IsEmbedding (Subtype.val ∘ φ) :=
    Topology.IsEmbedding.subtypeVal.comp φ.isEmbedding
  have hcont : ContMDiff 𝓘(ℝ, ι → ℝ) I ∞ (Subtype.val ∘ φ) := by
    rw [AddSubgroup.contMDiff_quotient_iff (I := 𝓘(ℝ, ι → ℝ)) (n := ∞)
      (commutingFlowStabilizer hcomm hc x) le_rfl (Subtype.val ∘ φ)]
    exact contMDiff_commutingFlowAction_apply hcomm hc x
  have himm : Manifold.IsImmersion 𝓘(ℝ, ι → ℝ) I ∞ (Subtype.val ∘ φ) := by
    refine hcont.isImmersion_of_injective_mfderiv (by simp) fun q ↦ ?_
    induction q using QuotientAddGroup.induction_on with
    | H v =>
      have hloc := AddSubgroup.isLocalDiffeomorph_quotientMk (I := 𝓘(ℝ, ι → ℝ)) (n := ∞)
        (commutingFlowStabilizer hcomm hc x) v
      have hcomp_eq : (Subtype.val ∘ φ) ∘ QuotientAddGroup.mk =
          fun w : ι → ℝ ↦ (commutingFlowAction hcomm hc w).toMul x := rfl
      have hmfd := mfderiv_comp v (hcont.mdifferentiableAt (by simp))
        (hloc.mdifferentiableAt (by simp))
      have hinj_o : Injective (mfderiv 𝓘(ℝ, ι → ℝ) I
          (fun w : ι → ℝ ↦ (commutingFlowAction hcomm hc w).toMul x) v) :=
        injective_mfderiv_commutingFlowAction_apply hcomm hc
          (hli _ (commutingFlowAction_apply_mem_connectedComponentIn hF hcomm hc hFY x v))
      have hsurj : Surjective
          (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ)
            (QuotientAddGroup.mk : (ι → ℝ) → (ι → ℝ) ⧸ commutingFlowStabilizer hcomm hc x) v) :=
        (hloc.isInvertible_mfderiv (by simp)).surjective
      intro a₁ a₂ ha
      obtain ⟨b₁, rfl⟩ := hsurj a₁
      obtain ⟨b₂, rfl⟩ := hsurj a₂
      have h2 (b : TangentSpace 𝓘(ℝ, ι → ℝ) v) :
          (mfderiv 𝓘(ℝ, ι → ℝ) I (Subtype.val ∘ φ) (QuotientAddGroup.mk v)
            (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) QuotientAddGroup.mk v b) : E) =
          mfderiv 𝓘(ℝ, ι → ℝ) I (fun w : ι → ℝ ↦ (commutingFlowAction hcomm hc w).toMul x) v b := by
        have hcomp := congrArg (fun g : (ι → ℝ) → M ↦ (mfderiv 𝓘(ℝ, ι → ℝ) I g v b : E)) hcomp_eq
        rw [hmfd] at hcomp
        exact hcomp
      exact congrArg _ (hinj_o ((h2 b₁).symm.trans ((by exact ha : (_ : E) = _).trans (h2 b₂))))
  exact ⟨himm, hemb⟩

/-- **Cocompactness of the stabilizer of a compact regular connected component.** -/
theorem compactSpace_quotient_commutingFlowStabilizer
    (hdim : Fintype.card ι + Fintype.card κ = finrank ℝ E)
    (hFY : ∀ i y, mfderiv I 𝓘(ℝ, κ → ℝ) F y (Y i y) = 0) {x : M}
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, κ → ℝ) F y)
    (hli : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, LinearIndependent ℝ fun i ↦ Y i y)
    (hL : IsCompact (connectedComponentIn (F ⁻¹' {F x}) x)) :
    CompactSpace ((ι → ℝ) ⧸ commutingFlowStabilizer hcomm hc x) :=
  have := isCompact_iff_compactSpace.1 hL
  (quotientCommutingFlowStabilizerHomeomorph hF hcomm hc hdim hFY hreg hli).symm.compactSpace

/-- **The stabilizer of a compact regular component spans `ι → ℝ`.** -/
theorem span_commutingFlowStabilizer_eq_top
    (hdim : Fintype.card ι + Fintype.card κ = finrank ℝ E)
    (hFY : ∀ i y, mfderiv I 𝓘(ℝ, κ → ℝ) F y (Y i y) = 0) {x : M}
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, κ → ℝ) F y)
    (hli : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, LinearIndependent ℝ fun i ↦ Y i y)
    (hL : IsCompact (connectedComponentIn (F ⁻¹' {F x}) x)) :
    Submodule.span ℝ (commutingFlowStabilizer hcomm hc x : Set (ι → ℝ)) = ⊤ := by
  have := compactSpace_quotient_commutingFlowStabilizer hF hcomm hc hdim hFY hreg hli hL
  exact AddSubgroup.span_eq_top_of_compactSpace_quotient _

/-- **Full-lattice structure of the stabilizer of a compact regular component.** -/
theorem isZLattice_commutingFlowStabilizer
    (hdim : Fintype.card ι + Fintype.card κ = finrank ℝ E)
    (hFY : ∀ i y, mfderiv I 𝓘(ℝ, κ → ℝ) F y (Y i y) = 0) {x : M}
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, κ → ℝ) F y)
    (hli : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, LinearIndependent ℝ fun i ↦ Y i y)
    (hL : IsCompact (connectedComponentIn (F ⁻¹' {F x}) x)) :
    have : DiscreteTopology (commutingFlowStabilizer hcomm hc x) :=
      discreteTopology_commutingFlowStabilizer hcomm hc (hli x (mem_connectedComponentIn rfl))
    IsZLattice ℝ (commutingFlowStabilizer hcomm hc x).toIntSubmodule :=
  have : DiscreteTopology (commutingFlowStabilizer hcomm hc x) :=
    discreteTopology_commutingFlowStabilizer hcomm hc (hli x (mem_connectedComponentIn rfl))
  ⟨span_commutingFlowStabilizer_eq_top hF hcomm hc hdim hFY hreg hli hL⟩

/-- **Rank of the stabilizer lattice of a compact regular component.** -/
theorem finrank_commutingFlowStabilizer
    (hdim : Fintype.card ι + Fintype.card κ = finrank ℝ E)
    (hFY : ∀ i y, mfderiv I 𝓘(ℝ, κ → ℝ) F y (Y i y) = 0) {x : M}
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, κ → ℝ) F y)
    (hli : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, LinearIndependent ℝ fun i ↦ Y i y)
    (hL : IsCompact (connectedComponentIn (F ⁻¹' {F x}) x)) :
    Module.finrank ℤ (commutingFlowStabilizer hcomm hc x).toIntSubmodule = Fintype.card ι := by
  have : DiscreteTopology (commutingFlowStabilizer hcomm hc x) :=
    discreteTopology_commutingFlowStabilizer hcomm hc (hli x (mem_connectedComponentIn rfl))
  have := isZLattice_commutingFlowStabilizer hF hcomm hc hdim hFY hreg hli hL
  rw [ZLattice.rank ℝ (commutingFlowStabilizer hcomm hc x).toIntSubmodule,
    Module.finrank_fintype_fun_eq_card]

/-- **Regular connected level components are cylinders.** Without compactness, a regular
connected component with stabilizer rank `r` is homeomorphic to `(ℝ / ℤ)^r × ℝ^(|ι| - r)`. -/
theorem nonempty_homeomorph_unitAddTorus_prod
    (hdim : Fintype.card ι + Fintype.card κ = finrank ℝ E)
    (hFY : ∀ i y, mfderiv I 𝓘(ℝ, κ → ℝ) F y (Y i y) = 0) {x : M}
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, κ → ℝ) F y)
    (hli : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, LinearIndependent ℝ fun i ↦ Y i y) :
    Nonempty (connectedComponentIn (F ⁻¹' {F x}) x ≃ₜ
      UnitAddTorus (Fin (Module.finrank ℤ (commutingFlowStabilizer hcomm hc x).toIntSubmodule)) ×
        (Fin (Fintype.card ι -
          Module.finrank ℤ (commutingFlowStabilizer hcomm hc x).toIntSubmodule) → ℝ)) := by
  have := discreteTopology_commutingFlowStabilizer hcomm hc (hli x (mem_connectedComponentIn rfl))
  obtain ⟨e⟩ := AddSubgroup.nonempty_quotient_continuousAddEquiv_unitAddTorus_prod
    (commutingFlowStabilizer hcomm hc x)
  rw [Module.finrank_fintype_fun_eq_card] at e
  exact ⟨(quotientCommutingFlowStabilizerHomeomorph hF hcomm hc hdim hFY hreg hli).symm.trans
    e.toHomeomorph⟩

/-- **Compact regular connected level components are tori.** -/
theorem nonempty_homeomorph_unitAddTorus
    (hdim : Fintype.card ι + Fintype.card κ = finrank ℝ E)
    (hFY : ∀ i y, mfderiv I 𝓘(ℝ, κ → ℝ) F y (Y i y) = 0) {x : M}
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, κ → ℝ) F y)
    (hli : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, LinearIndependent ℝ fun i ↦ Y i y)
    (hL : IsCompact (connectedComponentIn (F ⁻¹' {F x}) x)) :
    Nonempty (connectedComponentIn (F ⁻¹' {F x}) x ≃ₜ UnitAddTorus ι) := by
  set Λ := commutingFlowStabilizer hcomm hc x
  have := discreteTopology_commutingFlowStabilizer hcomm hc (hli x (mem_connectedComponentIn rfl))
  have := isZLattice_commutingFlowStabilizer hF hcomm hc hdim hFY hreg hli hL
  exact ⟨(quotientCommutingFlowStabilizerHomeomorph hF hcomm hc hdim hFY hreg hli).symm.trans
    (IsZLattice.basis Λ.toIntSubmodule).quotientLatticeEquiv.toHomeomorph⟩

omit hc in
/-- **Compact-fiber version of the torus theorem**, deriving completeness of every `Y i` from
compactness of all fibers of `F`. -/
theorem nonempty_homeomorph_unitAddTorus_of_isCompact_preimage
    (hdim : Fintype.card ι + Fintype.card κ = finrank ℝ E)
    (hFY : ∀ i y, mfderiv I 𝓘(ℝ, κ → ℝ) F y (Y i y) = 0)
    (hK : ∀ y, IsCompact (F ⁻¹' {F y})) {x : M}
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, κ → ℝ) F y)
    (hli : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, LinearIndependent ℝ fun i ↦ Y i y) :
    Nonempty (connectedComponentIn (F ⁻¹' {F x}) x ≃ₜ UnitAddTorus ι) := by
  have hc : ∀ i, IsCompleteVectorField (Y i) := fun i ↦
    isCompleteVectorField_of_mfderiv_eq_zero_of_isCompact_preimage
      ((Y i).contMDiff.of_le (by simp)) (hF.of_le (by simp)) hK (hFY i)
  have hL : IsCompact (connectedComponentIn (F ⁻¹' {F x}) x) := (hK x).connectedComponentIn x
  exact nonempty_homeomorph_unitAddTorus hF hcomm hc hdim hFY hreg hli hL

/-! ### Smooth period continuation along a local section -/

section PeriodContinuation

variable (hdim : Fintype.card ι + Fintype.card κ = finrank ℝ E)
  (hFY : ∀ i y, mfderiv I 𝓘(ℝ, κ → ℝ) F y (Y i y) = 0)
  {x : M} {t : Set (κ → ℝ)} {s : (κ → ℝ) → M}

include hdim hFY

/-- **Uniform discreteness of stabilizers along a local section.** For `(c, v)` near `(F x, 0)`,
the only period `v` of `s c` is `0`. -/
theorem eventually_eq_zero_of_mem_commutingFlowStabilizer_section
    (hli : LinearIndependent ℝ fun i ↦ Y i x)
    (ht : IsOpen t) (hxt : F x ∈ t) (hsx : s (F x) = x)
    (hs : ContMDiffOn 𝓘(ℝ, κ → ℝ) I ∞ s t) (hFs : ∀ c ∈ t, F (s c) = c) :
    ∀ᶠ q : (κ → ℝ) × (ι → ℝ) in 𝓝 (F x, 0),
      q.2 ∈ commutingFlowStabilizer hcomm hc (s q.1) → q.2 = 0 := by
  have hL := isLocalDiffeomorphAt_commutingFlowAction_section hF hcomm hc hdim hFY hli
    ht hxt hsx hs hFs
  set g := hL.localInverse
  have hT : g.target ∈ 𝓝 ((0 : ι → ℝ), F x) :=
    g.open_target.mem_nhds hL.localInverse_mem_target
  have h₁ : ∀ᶠ q : (κ → ℝ) × (ι → ℝ) in 𝓝 (F x, 0), (q.2, q.1) ∈ g.target :=
    continuous_swap.continuousAt.preimage_mem_nhds hT
  have h₂ : ∀ᶠ q : (κ → ℝ) × (ι → ℝ) in 𝓝 (F x, 0), ((0 : ι → ℝ), q.1) ∈ g.target :=
    (continuous_const.prodMk continuous_fst).continuousAt.preimage_mem_nhds hT
  filter_upwards [h₁, h₂] with ⟨c, v⟩ h₁ h₂ hv
  have hv' : (commutingFlowAction hcomm hc v).toMul (s c) =
      (commutingFlowAction hcomm hc 0).toMul (s c) := by
    rw [commutingFlowAction_zero_apply]
    exact (mem_commutingFlowStabilizer hcomm hc).1 hv
  have h := congrArg g hv'
  rw [hL.localInverse_left_inv h₁, hL.localInverse_left_inv h₂] at h
  exact (Prod.ext_iff.1 h).1

/-- **Smooth continuation of a single period along a local section.** -/
theorem exists_contDiffAt_mem_commutingFlowStabilizer_section
    (hli : LinearIndependent ℝ fun i ↦ Y i x)
    (ht : IsOpen t) (hxt : F x ∈ t) (hsx : s (F x) = x)
    (hs : ContMDiffOn 𝓘(ℝ, κ → ℝ) I ∞ s t) (hFs : ∀ c ∈ t, F (s c) = c) {v₀ : ι → ℝ}
    (hv₀ : v₀ ∈ commutingFlowStabilizer hcomm hc x) :
    ∃ p : (κ → ℝ) → ι → ℝ, p (F x) = v₀ ∧ ∀ᶠ c in 𝓝 (F x),
      ContDiffAt ℝ ∞ p c ∧ p c ∈ commutingFlowStabilizer hcomm hc (s c) := by
  have hL := isLocalDiffeomorphAt_commutingFlowAction_section hF hcomm hc hdim hFY hli
    ht hxt hsx hs hFs
  set P : (ι → ℝ) × (κ → ℝ) → M :=
    fun p ↦ (commutingFlowAction hcomm hc p.1).toMul (s p.2) with hP
  set g := hL.localInverse
  have hPx : P (0, F x) = x := by simp only [hP, commutingFlowAction_zero_apply, hsx]
  set Q : (κ → ℝ) → M := fun c ↦ (commutingFlowAction hcomm hc v₀).toMul (s c)
  have hQs : ContMDiffOn 𝓘(ℝ, κ → ℝ) I ∞ Q t :=
    (commutingFlowAction hcomm hc v₀).toMul.contMDiff.comp_contMDiffOn hs
  have hQx : Q (F x) = P (0, F x) := by
    dsimp [Q]; rw [hPx, hsx]; exact (mem_commutingFlowStabilizer hcomm hc).1 hv₀
  have hQc : ContinuousAt Q (F x) := hQs.continuousOn.continuousAt (ht.mem_nhds hxt)
  have hgQ : ContinuousAt (fun c ↦ g (Q c)) (F x) :=
    ContinuousAt.comp (hQx ▸ hL.continuousAt_localInverse) hQc
  have hg0 : g (Q (F x)) = (0, F x) := by
    rw [hQx]; exact hL.localInverse_left_inv hL.localInverse_mem_target
  refine ⟨fun c ↦ v₀ - (g (Q c)).1, by simp [hg0], ?_⟩
  have hsrc : ∀ᶠ c in 𝓝 (F x), Q c ∈ g.source :=
    hQc.preimage_mem_nhds (hQx ▸ g.open_source.mem_nhds hL.localInverse_mem_source)
  have htgt : ∀ᶠ c in 𝓝 (F x), (g (Q c)).2 ∈ t := by
    have h : Tendsto (fun c ↦ (g (Q c)).2) (𝓝 (F x)) (𝓝 (g (Q (F x))).2) :=
      (continuous_snd.tendsto _).comp hgQ
    rw [hg0] at h; exact h.eventually_mem (ht.mem_nhds hxt)
  filter_upwards [hsrc, htgt, ht.mem_nhds hxt] with c hcs hct hc'
  refine ⟨?_, ?_⟩
  · have h : ContMDiffAt 𝓘(ℝ, κ → ℝ) 𝓘(ℝ, ι → ℝ) ∞ (fun c ↦ (g (Q c)).1) c :=
      contMDiff_fst.contMDiffAt.comp c <|
        (hL.contMDiffOn_localInverse.contMDiffAt (g.open_source.mem_nhds hcs)).comp c
          (hQs.contMDiffAt (ht.mem_nhds hc'))
    exact contDiffAt_const.sub (contMDiffAt_iff_contDiffAt.1 h)
  · have hPg : P (g (Q c)) = Q c := hL.localInverse_right_inv hcs
    rw [hP] at hPg; dsimp only at hPg
    have h2 : (g (Q c)).2 = c := by
      have := congrArg F hPg
      rwa [apply_commutingFlowAction_of_mfderiv_eq_zero hcomm hc (hF.of_le (by simp)) hFY,
        apply_commutingFlowAction_of_mfderiv_eq_zero hcomm hc (hF.of_le (by simp)) hFY,
        hFs _ hct, hFs _ hc'] at this
    have h : (commutingFlowAction hcomm hc (g (Q c)).1).toMul (s c) =
        (commutingFlowAction hcomm hc v₀).toMul (s c) := by rwa [h2] at hPg
    rw [sub_eq_neg_add]
    exact (commutingFlowAction_apply_eq_iff hcomm hc).1 h

/-- **Local uniqueness of continuous period continuations along a local section.** -/
theorem eventuallyEq_of_mem_commutingFlowStabilizer_section
    (hli : LinearIndependent ℝ fun i ↦ Y i x)
    (ht : IsOpen t) (hxt : F x ∈ t) (hsx : s (F x) = x)
    (hs : ContMDiffOn 𝓘(ℝ, κ → ℝ) I ∞ s t) (hFs : ∀ c ∈ t, F (s c) = c)
    {p p' : (κ → ℝ) → ι → ℝ} (hp : ContinuousAt p (F x)) (hp' : ContinuousAt p' (F x))
    (hpp' : p (F x) = p' (F x))
    (hps : ∀ᶠ c in 𝓝 (F x), p c ∈ commutingFlowStabilizer hcomm hc (s c))
    (hps' : ∀ᶠ c in 𝓝 (F x), p' c ∈ commutingFlowStabilizer hcomm hc (s c)) :
    p =ᶠ[𝓝 (F x)] p' := by
  have hd : Tendsto (fun c ↦ (c, p c - p' c)) (𝓝 (F x)) (𝓝 (F x, 0)) := by
    have h := hp.tendsto.sub hp'.tendsto
    rw [hpp', sub_self] at h
    exact tendsto_id.prodMk_nhds h
  filter_upwards [hd.eventually (eventually_eq_zero_of_mem_commutingFlowStabilizer_section
    hF hcomm hc hdim hFY hli ht hxt hsx hs hFs), hps, hps'] with c hc hpc hpc'
  exact sub_eq_zero.1 (hc (sub_mem hpc hpc'))

private theorem eventually_exists_intCast_of_sum_smul_mem
    (hli_x : LinearIndependent ℝ fun i ↦ Y i x)
    (ht : IsOpen t) (hxt : F x ∈ t) (hsx : s (F x) = x)
    (hs : ContMDiffOn 𝓘(ℝ, κ → ℝ) I ∞ s t) (hFs : ∀ c ∈ t, F (s c) = c)
    (b : Basis ι ℝ (ι → ℝ))
    (hb : commutingFlowStabilizer hcomm hc x = AddSubgroup.closure (range b))
    {p : ι → (κ → ℝ) → ι → ℝ} (hpx : ∀ i, p i (F x) = b i)
    (hpc : ∀ i, ContinuousAt (p i) (F x))
    (hp : ∀ᶠ c in 𝓝 (F x), ∀ i, p i c ∈ commutingFlowStabilizer hcomm hc (s c))
    (hli : ∀ᶠ c in 𝓝 (F x), LinearIndependent ℝ fun i ↦ p i c) (a₀ : ι → ℝ) :
    ∀ᶠ z : (κ → ℝ) × (ι → ℝ) in 𝓝 (F x, a₀),
      ∑ i, z.2 i • p i z.1 ∈ commutingFlowStabilizer hcomm hc (s z.1) →
        ∃ n : ι → ℤ, z.2 = fun i ↦ (n i : ℝ) := by
  set Λ := commutingFlowStabilizer hcomm hc
  have hT (a' : ι → ℝ) :
      ContinuousAt (fun z : (κ → ℝ) × (ι → ℝ) ↦ ∑ i, (z.2 i - a' i) • p i z.1) (F x, a₀) := by
    have : ∀ i, ContinuousAt (fun z : (κ → ℝ) × (ι → ℝ) ↦ p i z.1) (F x, a₀) :=
      fun i ↦ (hpc i).comp (x := (F x, a₀)) continuousAt_fst
    fun_prop
  by_cases ha : ∃ n : ι → ℤ, a₀ = fun i ↦ (n i : ℝ)
  · obtain ⟨n, rfl⟩ := ha
    have hd : Tendsto (fun z : (κ → ℝ) × (ι → ℝ) ↦ (z.1, ∑ i, (z.2 i - n i) • p i z.1))
        (𝓝 (F x, fun i ↦ (n i : ℝ))) (𝓝 (F x, 0)) := by
      simpa using (continuousAt_fst.prodMk (hT fun i ↦ (n i : ℝ))).tendsto
    filter_upwards [hd.eventually (eventually_eq_zero_of_mem_commutingFlowStabilizer_section
      hF hcomm hc hdim hFY hli_x ht hxt hsx hs hFs), continuousAt_fst.tendsto.eventually hp,
      continuousAt_fst.tendsto.eventually hli] with z hz hpz hliz hmem
    have hsub : ∑ i, (z.2 i - n i) • p i z.1 ∈ Λ (s z.1) := by
      simp_rw [sub_smul, Finset.sum_sub_distrib]
      refine sub_mem hmem (sum_mem fun i _ ↦ ?_)
      rw [Int.cast_smul_eq_zsmul]
      exact zsmul_mem (hpz i) _
    exact ⟨n, funext fun i ↦ sub_eq_zero.1 <| Fintype.linearIndependent_iff.1 hliz _ (hz hsub) i⟩
  · have hnot : ∑ i, a₀ i • b i ∉ Λ x := by
      intro h
      rw [hb, ← Submodule.span_int_eq_addSubgroupClosure, Submodule.mem_toAddSubgroup,
        b.mem_span_iff_repr_mem ℤ, b.repr_sum_self] at h
      exact ha ⟨fun i ↦ (h i).choose, funext fun i ↦ by simpa using ((h i).choose_spec).symm⟩
    have hsc : ContinuousAt (fun z : (κ → ℝ) × (ι → ℝ) ↦ s z.1) (F x, a₀) :=
      (hs.continuousOn.continuousAt (ht.mem_nhds hxt)).comp (x := (F x, a₀)) continuousAt_fst
    have hT₀ : ContinuousAt (fun z : (κ → ℝ) × (ι → ℝ) ↦ ∑ i, z.2 i • p i z.1) (F x, a₀) := by
      simpa using hT 0
    have hG : ContinuousAt (fun z : (κ → ℝ) × (ι → ℝ) ↦
        (commutingFlowAction hcomm hc (∑ i, z.2 i • p i z.1)).toMul (s z.1)) (F x, a₀) :=
      (contMDiff_commutingFlowAction_uncurry hcomm hc).continuous.continuousAt.comp
        (f := fun z : (κ → ℝ) × (ι → ℝ) ↦ (∑ i, z.2 i • p i z.1, s z.1))
        (hT₀.prodMk hsc)
    have hne : ((commutingFlowAction hcomm hc (∑ i, a₀ i • p i (F x))).toMul (s (F x)),
        s (F x)) ∈ (diagonal M)ᶜ := by
      rw [mem_compl_iff, mem_diagonal_iff]
      simp only [hpx, hsx]
      exact fun h ↦ hnot ((mem_commutingFlowStabilizer hcomm hc).2 h)
    filter_upwards [(hG.prodMk hsc).preimage_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds
      hne)] with z hz hmem
    exact (hz (mem_diagonal_iff.2 ((mem_commutingFlowStabilizer hcomm hc).1 hmem))).elim

/-- **Smooth continuation of a period lattice basis along a local section.** -/
theorem exists_commutingFlowStabilizer_section_eq_closure
    (hli_x : LinearIndependent ℝ fun i ↦ Y i x)
    (ht : IsOpen t) (hxt : F x ∈ t) (hsx : s (F x) = x)
    (hs : ContMDiffOn 𝓘(ℝ, κ → ℝ) I ∞ s t) (hFs : ∀ c ∈ t, F (s c) = c)
    (b : Basis ι ℝ (ι → ℝ))
    (hb : commutingFlowStabilizer hcomm hc x = AddSubgroup.closure (range b)) :
    ∃ p : ι → (κ → ℝ) → ι → ℝ, (∀ i, p i (F x) = b i) ∧ ∀ᶠ c in 𝓝 (F x),
      (∀ i, ContDiffAt ℝ ∞ (p i) c) ∧ LinearIndependent ℝ (fun i ↦ p i c) ∧
        commutingFlowStabilizer hcomm hc (s c) =
          AddSubgroup.closure (range fun i ↦ p i c) := by
  classical
  set Λ := commutingFlowStabilizer hcomm hc
  have hbΛ (i : ι) : b i ∈ Λ x := hb ▸ AddSubgroup.subset_closure (mem_range_self i)
  choose p hpx hp using fun i ↦ exists_contDiffAt_mem_commutingFlowStabilizer_section
    hF hcomm hc hdim hFY hli_x ht hxt hsx hs hFs (hbΛ i)
  refine ⟨p, hpx, ?_⟩
  have hpc (i : ι) : ContinuousAt (p i) (F x) := (hp i).self_of_nhds.1.continuousAt
  have hp' : ∀ᶠ c in 𝓝 (F x), ∀ i, ContDiffAt ℝ ∞ (p i) c ∧ p i c ∈ Λ (s c) := eventually_all.2 hp
  have hli : ∀ᶠ c in 𝓝 (F x), LinearIndependent ℝ fun i ↦ p i c := by
    have hcont : ContinuousAt (fun c i ↦ p i c) (F x) := continuousAt_pi.2 hpc
    have hb' : (fun i ↦ p i (F x)) = b := funext hpx
    exact hcont.preimage_mem_nhds
      (hb' ▸ isOpen_setOfPred_linearIndependent.mem_nhds b.linearIndependent)
  have hcube : ∀ᶠ c in 𝓝 (F x), ∀ a ∈ Icc (0 : ι → ℝ) 1, ∑ i, a i • p i c ∈ Λ (s c) →
      ∃ n : ι → ℤ, a = fun i ↦ (n i : ℝ) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun a _ ↦
      eventually_exists_intCast_of_sum_smul_mem hF hcomm hc hdim hFY hli_x ht hxt hsx hs hFs b
        hb hpx hpc (hp'.mono fun _ h i ↦ (h i).2) hli a
  filter_upwards [hp', hli, hcube] with c hpc' hlic hcubec
  have hcl : AddSubgroup.closure (range fun i ↦ p i c) ≤ Λ (s c) :=
    AddSubgroup.closure_le _ |>.2 <| range_subset_iff.2 fun i ↦ (hpc' i).2
  refine ⟨fun i ↦ (hpc' i).1, hlic, le_antisymm (fun v hv ↦ ?_) hcl⟩
  set bc := basisOfPiSpaceOfLinearIndependent hlic
  have hbc : ⇑bc = fun i ↦ p i c := coe_basisOfPiSpaceOfLinearIndependent hlic
  have hfl : (ZSpan.floor bc v : ι → ℝ) ∈ AddSubgroup.closure (range fun i ↦ p i c) := by
    rw [← hbc, ← Submodule.span_int_eq_addSubgroupClosure]
    exact (ZSpan.floor bc v).2
  have hfr : ZSpan.fract bc v = ∑ i, Int.fract (bc.repr v i) • p i c := by
    conv_lhs => rw [← bc.sum_repr (ZSpan.fract bc v)]
    simp [ZSpan.repr_fract_apply, hbc]
  obtain ⟨n, hn⟩ := hcubec _ ⟨fun i ↦ Int.fract_nonneg _, fun i ↦ (Int.fract_lt_one _).le⟩
    (hfr ▸ ZSpan.fract_apply bc v ▸ sub_mem hv (hcl hfl))
  have h0 : ZSpan.fract bc v = 0 := by
    rw [hfr]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Int.fract_fract, congrFun hn i, Int.fract_intCast, zero_smul]
  rw [ZSpan.fract_apply, sub_eq_zero] at h0
  exact h0 ▸ hfl

/-- **Smooth period lattices near a compact regular connected component.** -/
theorem exists_commutingFlowStabilizer_section_eq_closure_of_isCompact
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, κ → ℝ) F y)
    (hli : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, LinearIndependent ℝ fun i ↦ Y i y)
    (hK : IsCompact (connectedComponentIn (F ⁻¹' {F x}) x))
    (ht : IsOpen t) (hxt : F x ∈ t) (hsx : s (F x) = x)
    (hs : ContMDiffOn 𝓘(ℝ, κ → ℝ) I ∞ s t) (hFs : ∀ c ∈ t, F (s c) = c) :
    ∃ p : ι → (κ → ℝ) → ι → ℝ, ∀ᶠ c in 𝓝 (F x),
      (∀ i, ContDiffAt ℝ ∞ (p i) c) ∧ LinearIndependent ℝ (fun i ↦ p i c) ∧
        commutingFlowStabilizer hcomm hc (s c) =
          AddSubgroup.closure (range fun i ↦ p i c) := by
  have hlix := hli x (mem_connectedComponentIn rfl)
  set Λ := commutingFlowStabilizer hcomm hc x
  have : DiscreteTopology Λ := discreteTopology_commutingFlowStabilizer hcomm hc hlix
  have : IsZLattice ℝ Λ.toIntSubmodule :=
    isZLattice_commutingFlowStabilizer hF hcomm hc hdim hFY hreg hli hK
  set bℤ := IsZLattice.basis Λ.toIntSubmodule
  have hb : Λ = AddSubgroup.closure (range (bℤ.ofZLatticeBasis ℝ Λ.toIntSubmodule)) := by
    rw [← Submodule.span_int_eq_addSubgroupClosure, bℤ.ofZLatticeBasis_span ℝ,
      AddSubgroup.toIntSubmodule_toAddSubgroup]
  exact (exists_commutingFlowStabilizer_section_eq_closure hF hcomm hc hdim hFY
    hlix ht hxt hsx hs hFs _ hb).imp fun p hp ↦ hp.2

omit hc in
/-- **Compact-fiber version of smooth period continuation along a local section.** -/
theorem exists_commutingFlowStabilizer_section_eq_closure_of_isCompact_preimage
    (hKF : ∀ y, IsCompact (F ⁻¹' {F y}))
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, κ → ℝ) F y)
    (hli : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, LinearIndependent ℝ fun i ↦ Y i y)
    (ht : IsOpen t) (hxt : F x ∈ t) (hsx : s (F x) = x)
    (hs : ContMDiffOn 𝓘(ℝ, κ → ℝ) I ∞ s t) (hFs : ∀ c ∈ t, F (s c) = c) :
    let hc : ∀ i, IsCompleteVectorField (Y i) := fun i ↦
      isCompleteVectorField_of_mfderiv_eq_zero_of_isCompact_preimage
        ((Y i).contMDiff.of_le (by simp)) (hF.of_le (by simp)) hKF (hFY i)
    ∃ p : ι → (κ → ℝ) → ι → ℝ, ∀ᶠ c in 𝓝 (F x),
      (∀ i, ContDiffAt ℝ ∞ (p i) c) ∧ LinearIndependent ℝ (fun i ↦ p i c) ∧
        commutingFlowStabilizer hcomm hc (s c) =
          AddSubgroup.closure (range fun i ↦ p i c) :=
  exists_commutingFlowStabilizer_section_eq_closure_of_isCompact hF hcomm _ hdim hFY
    hreg hli ((hKF x).connectedComponentIn x) ht hxt hsx hs hFs

end PeriodContinuation

end

/-- **Linear independence of `Y i (s c)` persists near `F x` along a continuous section.** -/
theorem eventually_linearIndependent_comp_section
    {E H M κ ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [Fintype κ] [Finite ι]
    {F : M → κ → ℝ} {Y : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    {x : M} (hli_x : LinearIndependent ℝ fun i ↦ Y i x)
    {t : Set (κ → ℝ)} (ht : IsOpen t) (hxt : F x ∈ t) {s : (κ → ℝ) → M} (hsx : s (F x) = x)
    (hs : ContMDiffOn 𝓘(ℝ, κ → ℝ) I ∞ s t) :
    ∀ᶠ c in 𝓝 (F x), LinearIndependent ℝ fun i ↦ Y i (s c) := by
  let e := trivializationAt E (TangentSpace I) x
  have hx_base : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x
  have hcont_s : ContinuousAt s (F x) := hs.continuousOn.continuousAt (ht.mem_nhds hxt)
  have hbase : ∀ᶠ c in 𝓝 (F x), s c ∈ e.baseSet :=
    hcont_s.preimage_mem_nhds (e.open_baseSet.mem_nhds (by rw [hsx]; exact hx_base))
  have hcont_triv : ContinuousAt (fun c i ↦ e.continuousLinearMapAt ℝ (s c) (Y i (s c))) (F x) := by
    refine continuousAt_pi.2 fun i ↦ ?_
    have he : ContinuousAt (fun y ↦ (e (⟨y, Y i y⟩ : TangentBundle I M)).2) x :=
      continuous_snd.continuousAt.comp
        ((e.continuousAt (e.mem_source.2 hx_base)).comp (Y i).contMDiff.continuous.continuousAt)
    refine (he.comp_of_eq hcont_s hsx).congr ?_
    filter_upwards [hbase] with c hc
    exact (e.continuousLinearMapAt_apply_of_mem ℝ hc (Y i (s c))).symm
  have hat0 : (fun i ↦ e.continuousLinearMapAt ℝ (s (F x)) (Y i (s (F x)))) =
      fun i ↦ @id E (Y i x) := by
    funext i; rw [hsx]; exact TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self x (Y i x)
  have hli_E : LinearIndependent ℝ fun i ↦ @id E (Y i x) := hli_x
  have hlin_open := hcont_triv.preimage_mem_nhds
    (hat0 ▸ isOpen_setOfPred_linearIndependent (E := E) (𝕜 := ℝ).mem_nhds hli_E)
  filter_upwards [hbase, hlin_open] with c _ hcl
  exact hcl.of_comp (e.continuousLinearMapAt ℝ (s c)).toLinearMap

end Manifold
