module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.UniformFlatCharts
public import TauCeti.Geometry.Manifold.Flow.Basic

import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Measure
import TauCeti.Geometry.Manifold.IntegralCurve.Maximal
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Maximal Vertical Flow, Local Flow-Invariance, and Total Flow

Under standard Lean axioms, vertical-flow infrastructure for marked
`Dynamics.TranslationStructure`s on a compact
connected smooth surface `S₀`:

1. **Maximal vertical flow on `(Set.range p₀)ᶜ`**: lifts `Dynamics.complexVerticalVec` to the
   open regular submanifold `Dynamics.RegularSurface`, proves `C^1` regularity, transports
   `TauCeti.flowOf` to `Dynamics.verticalFlow` on `Dynamics.verticalFlowDomain`, and establishes
   its local flat-chart formula, marked-diffeomorphism equivariance, and geodesic time-rescaling.
2. **Local flow-invariance and total measurable flow**: constructs the local homeomorphism
   `Dynamics.verticalFlowLocalHomeo`, proves `α.complexCovector` and `areaMeasure α` are locally
   vertical-flow-invariant (`Dynamics.IsLocalVerticalFlowInvariant`), proves closure under
   diffeomorphisms and diagonal deformations, defines `Dynamics.NoVerticalSaddleConnection`, and
   constructs the measurable total flow `Dynamics.verticalFlowTotal`.
-/

@[expose] public section

noncomputable section

open Bundle Filter MeasureTheory Module Set Topology
open scoped ContDiff Dynamics ENNReal Manifold

namespace Dynamics

/-! ### 1. Regular vertical vector field and maximal vertical flow -/

section MaximalVerticalFlow

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀]
  {m : ℕ} {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- Canonical vertical unit vector field restricted to `RegularSurface α`. -/
def regVerticalVec (α : TranslationStructure S₀ p₀ κ) (y : RegularSurface α) :
    TangentSpace 𝓘(ℝ, ℂ) y :=
  complexVerticalVec α y.1

/-- The regular vertical vector field `regVerticalVec α` is `C^1` on `RegularSurface α`. -/
theorem contMDiff_regVerticalVec (α : TranslationStructure S₀ p₀ κ) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent 1 (fun y : RegularSurface α ↦
      (⟨y, regVerticalVec α y⟩ : TangentBundle 𝓘(ℝ, ℂ) (RegularSurface α))) := by
  let _ : IsManifold 𝓘(ℝ, ℂ) ∞ (ComplexSurface α) :=
    isManifold_real_infty_of_complex_one (M := ComplexSurface α)
  let _ : IsManifold 𝓘(ℝ, ℂ) 1 (ComplexSurface α) :=
    (isManifold_real_infty_of_complex_one (M := ComplexSurface α)).of_le (by simp)
  let _ : IsManifold 𝓘(ℝ, ℂ) 1 (RegularSurface α) :=
    (inferInstance : IsManifold 𝓘(ℝ, ℂ) ∞ (RegularSurface α)).of_le (by simp)
  intro y₀
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_id, ?_⟩
  let e := chartAt ℂ (y₀ : ComplexSurface α)
  let f : RegularSurface α → ℂ := fun y ↦
    Complex.I / α.complexOneForm.coeff e (e (y : ComplexSurface α))
  have hf_cd : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f y₀ := by
    have he_cd : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (fun y : RegularSurface α ↦ e (y : ComplexSurface α))
        y₀ :=
      (((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (H := ℂ) (x := (y₀ : ComplexSurface α))
        (n := ((⊤ : ℕ∞) : WithTop ℕ∞))).of_le (by simp) (y₀ : ComplexSurface α)
          (mem_chart_source ℂ (y₀ : ComplexSurface α))).contMDiffAt
        (e.open_source.mem_nhds (mem_chart_source ℂ (y₀ : ComplexSurface α)))).comp y₀
          contMDiff_subtype_val.contMDiffAt
    have hana : AnalyticAt ℂ (α.complexOneForm.coeff e) (e (y₀ : ComplexSurface α)) :=
      (α.complexOneForm.holomorphicAt_iff_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (y₀ : ComplexSurface α))
        (mem_chart_source ℂ (y₀ : ComplexSurface α))).mp
        (α.complexOneForm_holomorphic (y₀ : ComplexSurface α))
    have hne : α.complexOneForm.coeff e (e (y₀ : ComplexSurface α)) ≠ 0 := by
      have hnot : (toComplexSurface α).symm y₀.1 ∉ Set.range p₀ :=
        (mem_regularOpens_iff α y₀.1).mp y₀.2
      have hpt : toComplexSurface α ((toComplexSurface α).symm y₀.1) = y₀.1 :=
        (toComplexSurface α).apply_symm_apply y₀.1
      have h1 := complexOneForm_coeff_ne_zero_of_notMem_range α
        (IsManifold.chart_mem_maximalAtlas y₀.1) hnot
        (hpt.symm ▸ mem_chart_source ℂ y₀.1)
      exact hpt ▸ h1
    have hdiv_cd : ContDiffAt ℝ 1 (fun z : ℂ ↦ Complex.I / α.complexOneForm.coeff e z)
        (e (y₀ : ComplexSurface α)) :=
      (contDiffAt_const.div (hana.contDiffAt (n := 1)) hne).restrict_scalars ℝ
    exact ContMDiffAt.comp (g := fun z : ℂ ↦ Complex.I / α.complexOneForm.coeff e z)
      y₀ hdiv_cd.contMDiffAt he_cd
  refine hf_cd.congr_of_eventuallyEq ?_
  filter_upwards [
    (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ) : RegularSurface α → Type _) y₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ) : RegularSurface α → Type _) y₀),
    continuousAt_subtype_val.eventually (e.open_source.mem_nhds
      (mem_chart_source ℂ (y₀ : ComplexSurface α))),
    TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
      (I := 𝓘(ℝ, ℂ)) y₀] with y hyB hye hsymm
  have hy_not : (toComplexSurface α).symm y.1 ∉ Set.range p₀ :=
    (mem_regularOpens_iff α y.1).mp y.2
  have hys : toComplexSurface α ((toComplexSurface α).symm y.1) ∈ e.source := by
    simpa [(toComplexSurface α).apply_symm_apply] using hye
  have hvec := complexVerticalVec_eq_symmL α (y₀ : ComplexSurface α) hy_not hys
  simp only [(toComplexSurface α).apply_symm_apply] at hvec
  let tr := trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ) : RegularSurface α → Type _) y₀
  have htriv_eq : regVerticalVec α y = tr.symmL ℝ y (f y) := by
    have h1 := hsymm (f y)
    rw [TauCeti.Manifold.tangentSpaceOpenEquiv_apply] at h1
    exact hvec.trans h1.symm
  change (tr ⟨y, regVerticalVec α y⟩).2 = f y
  rw [htriv_eq, tr.symmL_apply hyB]
  exact congrArg Prod.snd (tr.apply_mk_symm hyB (f y))

/-- Embed a regular point `x ∉ Set.range p₀` into `RegularSurface α`. -/
def regOf (α : TranslationStructure S₀ p₀ κ) {x : S₀} (hx : x ∉ Set.range p₀) :
    RegularSurface α :=
  ⟨toComplexSurface α x, (mem_regularOpens_iff α _).mpr (by simpa using hx)⟩

@[simp] lemma regOf_val (α : TranslationStructure S₀ p₀ κ) {x : S₀} (hx : x ∉ Set.range p₀) :
    (regOf α hx : ComplexSurface α) = toComplexSurface α x := rfl

/-- The maximal domain of the vertical flow on `S₀`, consisting of pairs `(s, x)` with
`x ∉ Set.range p₀` such that the maximal vertical trajectory through `x` exists at time `s`. -/
def verticalFlowDomain (α : TranslationStructure S₀ p₀ κ) : Set (ℝ × S₀) :=
  {p | ∃ hx : p.2 ∉ Set.range p₀, (p.1, regOf α hx) ∈ TauCeti.flowDomain (regVerticalVec α)}

/-- The maximal vertical flow `verticalFlow α s x` on `S₀` (fixing marked points and junk-valued
at `x` outside `verticalFlowDomain α`). -/
def verticalFlow (α : TranslationStructure S₀ p₀ κ) (s : ℝ) (x : S₀) : S₀ :=
  let _ := Classical.dec (x ∉ Set.range p₀)
  if hx : x ∉ Set.range p₀ then
    (toComplexSurface α).symm ((TauCeti.flowOf (regVerticalVec α) s (regOf α hx)).1)
  else x

lemma mem_verticalFlowDomain_iff (α : TranslationStructure S₀ p₀ κ) {s : ℝ} {x : S₀} :
    (s, x) ∈ verticalFlowDomain α ↔
      ∃ hx : x ∉ Set.range p₀, (s, regOf α hx) ∈ TauCeti.flowDomain (regVerticalVec α) := Iff.rfl

lemma verticalFlow_of_notMem_range (α : TranslationStructure S₀ p₀ κ) (s : ℝ) {x : S₀}
    (hx : x ∉ Set.range p₀) :
    verticalFlow α s x =
      (toComplexSurface α).symm ((TauCeti.flowOf (regVerticalVec α) s (regOf α hx)).1) := by
  simp only [verticalFlow, dite_eq_left hx]

private lemma isManifold_regularSurface_one (α : TranslationStructure S₀ p₀ κ) :
    IsManifold 𝓘(ℝ, ℂ) 1 (RegularSurface α) := by
  let _ : IsManifold 𝓘(ℝ, ℂ) ∞ (ComplexSurface α) :=
    isManifold_real_infty_of_complex_one (M := ComplexSurface α)
  exact (inferInstance : IsManifold 𝓘(ℝ, ℂ) ∞ (RegularSurface α)).of_le (by simp)

/-- Every regular point is in `verticalFlowDomain α` at time `0`. -/
lemma zero_mem_verticalFlowDomain (α : TranslationStructure S₀ p₀ κ) {x : S₀}
    (hx : x ∉ Set.range p₀) :
    ((0 : ℝ), x) ∈ verticalFlowDomain α := by
  let _ := isManifold_regularSurface_one α
  exact ⟨hx, TauCeti.mem_flowDomain_zero (contMDiff_regVerticalVec α) (regOf α hx)⟩

/-- At time `0`, `verticalFlow α 0` is the identity. -/
@[simp] lemma verticalFlow_zero (α : TranslationStructure S₀ p₀ κ) (x : S₀) :
    verticalFlow α 0 x = x := by
  by_cases hx : x ∉ Set.range p₀
  · rw [verticalFlow_of_notMem_range α 0 hx, TauCeti.flowOf_zero, regOf_val,
      (toComplexSurface α).symm_apply_apply]
  · simp only [verticalFlow, dite_eq_right hx]

/-- Along any regular initial point, `verticalFlow α s x` stays outside `Set.range p₀`. -/
lemma verticalFlow_notMem_range (α : TranslationStructure S₀ p₀ κ) (s : ℝ) {x : S₀}
    (hx : x ∉ Set.range p₀) :
    verticalFlow α s x ∉ Set.range p₀ := by
  rw [verticalFlow_of_notMem_range α s hx]
  exact (mem_regularOpens_iff α _).mp (TauCeti.flowOf (regVerticalVec α) s (regOf α hx)).2

lemma regOf_verticalFlow (α : TranslationStructure S₀ p₀ κ) (s : ℝ) {x : S₀}
    (hx : x ∉ Set.range p₀) :
    regOf α (verticalFlow_notMem_range α s hx) =
      TauCeti.flowOf (regVerticalVec α) s (regOf α hx) := by
  apply Subtype.ext
  rw [regOf_val, verticalFlow_of_notMem_range α s hx, (toComplexSurface α).apply_symm_apply]

/-- The maximal vertical flow domain `verticalFlowDomain α` is open in `ℝ × S₀`. -/
theorem isOpen_verticalFlowDomain (α : TranslationStructure S₀ p₀ κ) :
    IsOpen (verticalFlowDomain α) := by
  let _ : IsManifold 𝓘(ℝ, ℂ) ∞ (ComplexSurface α) :=
    isManifold_real_infty_of_complex_one (M := ComplexSurface α)
  let _ : IsManifold 𝓘(ℝ, ℂ) 1 (RegularSurface α) :=
    (inferInstance : IsManifold 𝓘(ℝ, ℂ) ∞ (RegularSurface α)).of_le (by simp)
  have hopen := TauCeti.isOpen_flowDomain (contMDiff_regVerticalVec α)
  let ψ : ℝ × RegularSurface α → ℝ × S₀ := fun p ↦ (p.1, (toComplexSurface α).symm p.2.1)
  have hψ_open : IsOpenMap ψ :=
    IsOpenMap.id.prodMap ((toComplexSurface α).symm.isOpenMap.comp
      (regularOpens α).isOpen.isOpenMap_subtype_val)
  have himg : verticalFlowDomain α = ψ '' TauCeti.flowDomain (regVerticalVec α) := by
    ext ⟨s, x⟩
    constructor
    · rintro ⟨hx, hmem⟩
      exact ⟨(s, regOf α hx), hmem, Prod.ext rfl ((toComplexSurface α).symm_apply_apply x)⟩
    · rintro ⟨⟨s', y⟩, hmem, heq⟩
      have hs : s' = s := congrArg Prod.fst heq
      have hx_eq : (toComplexSurface α).symm y.1 = x := congrArg Prod.snd heq
      have hx : x ∉ Set.range p₀ := hx_eq ▸ (mem_regularOpens_iff α y.1).mp y.2
      have hy : regOf α hx = y := Subtype.ext <| by
        rw [regOf_val, ← hx_eq, (toComplexSurface α).apply_symm_apply]
      exact ⟨hx, by rwa [← hs, hy]⟩
  rw [himg]
  exact hψ_open _ hopen

/-- Domain-aware group law for `verticalFlow α`. -/
theorem verticalFlow_add (α : TranslationStructure S₀ p₀ κ) {s t : ℝ} {x : S₀}
    (hs : (s, x) ∈ verticalFlowDomain α) (ht : (t, verticalFlow α s x) ∈ verticalFlowDomain α) :
    (s + t, x) ∈ verticalFlowDomain α ∧
      verticalFlow α t (verticalFlow α s x) = verticalFlow α (s + t) x := by
  let _ := isManifold_regularSurface_one α
  obtain ⟨hx, hs'⟩ := hs
  obtain ⟨hfx, ht'⟩ := ht
  have hreg : regOf α hfx = TauCeti.flowOf (regVerticalVec α) s (regOf α hx) :=
    regOf_verticalFlow α s hx
  rw [hreg] at ht'
  obtain ⟨hst, heq⟩ := TauCeti.flowOf_add (contMDiff_regVerticalVec α) hs' ht'
  refine ⟨⟨hx, hst⟩, ?_⟩
  rw [verticalFlow_of_notMem_range α t hfx, verticalFlow_of_notMem_range α (s + t) hx, hreg, heq]

/-- Reversibility of membership in `verticalFlowDomain α`. -/
theorem neg_mem_verticalFlowDomain (α : TranslationStructure S₀ p₀ κ) {s : ℝ} {x : S₀}
    (hs : (s, x) ∈ verticalFlowDomain α) :
    (-s, verticalFlow α s x) ∈ verticalFlowDomain α := by
  let _ := isManifold_regularSurface_one α
  obtain ⟨hx, hs'⟩ := hs
  refine ⟨verticalFlow_notMem_range α s hx, ?_⟩
  rw [regOf_verticalFlow α s hx]
  exact TauCeti.neg_mem_flowDomain_flowOf (contMDiff_regVerticalVec α) hs'

/-- Flowing backward by `-s` undoes `verticalFlow α s`. -/
theorem verticalFlow_neg_verticalFlow (α : TranslationStructure S₀ p₀ κ) {s : ℝ} {x : S₀}
    (hs : (s, x) ∈ verticalFlowDomain α) :
    verticalFlow α (-s) (verticalFlow α s x) = x := by
  rw [(verticalFlow_add α hs (neg_mem_verticalFlowDomain α hs)).2, add_neg_cancel,
    verticalFlow_zero]

/-- For fixed `x ∉ Set.range p₀`, the domain slice `{s | (s, x) ∈ verticalFlowDomain α}` is
order-connected. -/
lemma ordConnected_verticalFlowDomain_slice (α : TranslationStructure S₀ p₀ κ) (x : S₀) :
    {s : ℝ | (s, x) ∈ verticalFlowDomain α}.OrdConnected := by
  by_cases hx : x ∉ Set.range p₀
  · have heq : {s : ℝ | (s, x) ∈ verticalFlowDomain α} =
        maximalIntegralCurveInterval (regVerticalVec α) (regOf α hx) := by
      ext s
      simp only [mem_ofPred_eq, mem_verticalFlowDomain_iff, TauCeti.mem_flowDomain]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hx, h⟩⟩
    rw [heq]
    exact ordConnected_maximalIntegralCurveInterval
  · have heq : {s : ℝ | (s, x) ∈ verticalFlowDomain α} = ∅ := by
      ext s
      simp only [mem_ofPred_eq, mem_verticalFlowDomain_iff, Set.mem_empty_iff_false, iff_false,
        not_exists]
      intro h; exact absurd h hx
    rw [heq]; exact Set.ordConnected_empty

/-- Joint `C^1` regularity of `verticalFlow α` on `verticalFlowDomain α`. -/
theorem contMDiffOn_verticalFlow (α : TranslationStructure S₀ p₀ κ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) 1
      (fun p : ℝ × S₀ ↦ verticalFlow α p.1 p.2) (verticalFlowDomain α) := by
  let _ : IsManifold 𝓘(ℝ, ℂ) ∞ (ComplexSurface α) :=
    isManifold_real_infty_of_complex_one (M := ComplexSurface α)
  let _ : IsManifold 𝓘(ℝ, ℂ) 1 (RegularSurface α) :=
    (inferInstance : IsManifold 𝓘(ℝ, ℂ) ∞ (RegularSurface α)).of_le (by simp)
  have hflow := TauCeti.contMDiffOn_flowOf (n := 1) le_rfl (contMDiff_regVerticalVec α)
  intro p hp
  obtain ⟨hx, hp'⟩ := hp
  have hopen_reg : IsOpen ((Set.range p₀)ᶜ : Set S₀) :=
    (Set.finite_range p₀).isClosed.isOpen_compl
  let subMap : ℝ × S₀ → RegularSurface α := fun q ↦
    let _ := Classical.dec (q.2 ∉ Set.range p₀)
    if hq : q.2 ∉ Set.range p₀ then regOf α hq else regOf α hx
  have hsub_cd : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) 1 subMap p := by
    have hcomp_val : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) 1
        (fun q : ℝ × S₀ ↦ toComplexSurface α q.2) p :=
      (contMDiff_toComplexSurface α).contMDiffAt.comp p contMDiffAt_snd
    rw [ContMDiffAt, ContMDiffWithinAt,
      ← ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff subMap Set.univ p]
    refine hcomp_val.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds (hopen_reg.mem_nhds hx)] with q hq
    have hq' : q.2 ∉ Set.range p₀ := hq
    simp only [Function.comp_apply, subMap, dite_eq_left hq', regOf_val]
  have hlift_cd : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 1
      (fun q : ℝ × S₀ ↦ (q.1, subMap q)) p :=
    contMDiffAt_fst.prodMk hsub_cd
  have hsub_p : subMap p = regOf α hx := by simp only [subMap, dite_eq_left hx]
  have hflow_at : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) 1
      (fun q : ℝ × RegularSurface α ↦ TauCeti.flowOf (regVerticalVec α) q.1 q.2)
      (p.1, regOf α hx) :=
    hflow.contMDiffAt ((TauCeti.isOpen_flowDomain (contMDiff_regVerticalVec α)).mem_nhds hp')
  have hval_cd : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1
      (fun y : RegularSurface α ↦ (toComplexSurface α).symm y.1)
      (TauCeti.flowOf (regVerticalVec α) p.1 (regOf α hx)) :=
    (contMDiff_fromComplexSurface α).contMDiffAt.comp _ contMDiff_subtype_val.contMDiffAt
  have htot : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) 1
      ((fun y : RegularSurface α ↦ (toComplexSurface α).symm y.1) ∘
        fun q : ℝ × RegularSurface α ↦ TauCeti.flowOf (regVerticalVec α) q.1 q.2)
      (p.1, subMap p) := by
    rw [hsub_p]; exact hval_cd.comp (p.1, regOf α hx) hflow_at
  have hcomp := (htot.comp p hlift_cd).contMDiffWithinAt (s := verticalFlowDomain α)
  refine hcomp.congr_of_eventuallyEq ?_
    (by simp only [Function.comp_apply, verticalFlow, subMap, dite_eq_left hx])
  filter_upwards [nhdsWithin_le_nhds
    (continuousAt_snd.preimage_mem_nhds (hopen_reg.mem_nhds hx))] with q hq
  have hq' : q.2 ∉ Set.range p₀ := hq
  simp only [Function.comp_apply, verticalFlow, subMap, dite_eq_left hq']

/-- Joint continuity of `verticalFlow α` on `verticalFlowDomain α`. -/
theorem continuousOn_verticalFlow (α : TranslationStructure S₀ p₀ κ) :
    ContinuousOn (fun p : ℝ × S₀ ↦ verticalFlow α p.1 p.2) (verticalFlowDomain α) :=
  (contMDiffOn_verticalFlow α).continuousOn

/-- At every point `(s, x) ∈ verticalFlowDomain α`, the `α.complexCovector` velocity of
`u ↦ verticalFlow α u x` is `Complex.I`. -/
theorem complexCovector_curveVelocity_verticalFlow (α : TranslationStructure S₀ p₀ κ)
    {s : ℝ} {x : S₀} (hs : (s, x) ∈ verticalFlowDomain α) :
    α.complexCovector (verticalFlow α s x)
      (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) (fun u ↦ verticalFlow α u x) s) = Complex.I := by
  let _ := isManifold_regularSurface_one α
  obtain ⟨hx, hs'⟩ := hs
  let γR : ℝ → RegularSurface α := fun u ↦ TauCeti.flowOf (regVerticalVec α) u (regOf α hx)
  have hγR_md : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) γR s :=
    TauCeti.mdifferentiableAt_flowOf (contMDiff_regVerticalVec α) hs'
  have hvelR : TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) γR s = regVerticalVec α (γR s) :=
    TauCeti.curveVelocity_flowOf (contMDiff_regVerticalVec α) hs'
  have hcov_eq := complexCovector_eq_holomorphicRealCovector α (verticalFlow α s x)
    (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) (fun u ↦ verticalFlow α u x) s)
  rw [hcov_eq]
  have hto_eq : toComplexSurface α ∘ (fun u ↦ verticalFlow α u x) = Subtype.val ∘ γR := by
    funext u
    simp only [Function.comp_apply, γR, verticalFlow_of_notMem_range α u hx,
      (toComplexSurface α).apply_symm_apply]
  have hγ_md : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun u ↦ verticalFlow α u x) s := by
    have heq : (fun u ↦ verticalFlow α u x) = (toComplexSurface α).symm ∘ Subtype.val ∘ γR := by
      funext u; simp [γR, verticalFlow_of_notMem_range α u hx]
    rw [heq]
    exact (((contMDiff_fromComplexSurface α).mdifferentiable one_ne_zero) _).comp s
      ((contMDiff_subtype_val.contMDiffAt.mdifferentiableAt one_ne_zero).comp s hγR_md)
  have hto_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α) (verticalFlow α s x) :=
    (contMDiff_toComplexSurface α).mdifferentiable one_ne_zero _
  have hc := mfderiv_comp (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ)) s hto_md hγ_md
  have h1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α) (verticalFlow α s x)
        (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun u ↦ verticalFlow α u x) s (1 : TangentSpace 𝓘(ℝ) s)) =
      mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (toComplexSurface α ∘ fun u ↦ verticalFlow α u x) s
        (1 : TangentSpace 𝓘(ℝ) s) :=
    congrArg (fun L ↦ L (1 : TangentSpace 𝓘(ℝ) s)) hc.symm
  rw [TauCeti.Manifold.curveVelocity_apply]
  refine (congrArg
    (holomorphicRealCovector α.complexOneForm
      (toComplexSurface α (verticalFlow α s x))) h1).trans ?_
  change holomorphicRealCovector α.complexOneForm
      ((toComplexSurface α ∘ fun u ↦ verticalFlow α u x) s)
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (toComplexSurface α ∘ fun u ↦ verticalFlow α u x) s
        (1 : TangentSpace 𝓘(ℝ) s)) = Complex.I
  rw [hto_eq]
  change holomorphicRealCovector α.complexOneForm (γR s).1
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (Subtype.val ∘ γR) s (1 : TangentSpace 𝓘(ℝ) s)) = Complex.I
  rw [TauCeti.Manifold.mfderiv_subtype_val_comp_apply]
  have hvelR' : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γR s (1 : TangentSpace 𝓘(ℝ) s) =
      regVerticalVec α (γR s) := by
    rw [TauCeti.Manifold.curveVelocity_apply] at hvelR; exact hvelR
  refine (congrArg (holomorphicRealCovector α.complexOneForm (γR s).1) hvelR').trans ?_
  change holomorphicRealCovector α.complexOneForm (γR s).1
    (complexVerticalVec α (γR s).1) = Complex.I
  have hnot : (toComplexSurface α).symm (γR s).1 ∉ Set.range p₀ :=
    (mem_regularOpens_iff α (γR s).1).mp (γR s).2
  have hbase := holomorphicRealCovector_complexVerticalVec α hnot
  have hpt : toComplexSurface α ((toComplexSurface α).symm (γR s).1) = (γR s).1 :=
    (toComplexSurface α).apply_symm_apply (γR s).1
  exact hpt ▸ hbase

/-- **Uniqueness characterization of `verticalFlow`**: any regular `C^1` curve on `Ioo a b`
straddling `0` with `α.complexCovector`-velocity `Complex.I` agrees with `verticalFlow α` on
`Ioo a b`. -/
theorem verticalFlow_eq_of_curve (α : TranslationStructure S₀ p₀ κ) {γ : ℝ → S₀} {a b : ℝ}
    (h0 : (0 : ℝ) ∈ Set.Ioo a b) (hγ_reg : ∀ s ∈ Set.Ioo a b, γ s ∉ Set.range p₀)
    (hγ_md : ∀ s ∈ Set.Ioo a b, MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) γ s)
    (hγ_vel : ∀ s ∈ Set.Ioo a b,
      α.complexCovector (γ s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) γ s) = Complex.I) :
    ∀ s ∈ Set.Ioo a b, (s, γ 0) ∈ verticalFlowDomain α ∧ verticalFlow α s (γ 0) = γ s := by
  let _ : IsManifold 𝓘(ℝ, ℂ) ∞ (ComplexSurface α) :=
    isManifold_real_infty_of_complex_one (M := ComplexSurface α)
  let _ : IsManifold 𝓘(ℝ, ℂ) 1 (RegularSurface α) :=
    (inferInstance : IsManifold 𝓘(ℝ, ℂ) ∞ (RegularSurface α)).of_le (by simp)
  have hx₀ : γ 0 ∉ Set.range p₀ := hγ_reg 0 h0
  let γR : ℝ → RegularSurface α := fun s ↦
    let _ := Classical.dec (s ∈ Set.Ioo a b)
    if hs : s ∈ Set.Ioo a b then regOf α (hγ_reg s hs) else regOf α hx₀
  have hγR_apply : ∀ s (hs : s ∈ Set.Ioo a b), γR s = regOf α (hγ_reg s hs) := fun s hs ↦ by
    dsimp only [γR]; exact dite_eq_left hs
  have hγR0 : γR 0 = regOf α hx₀ := hγR_apply 0 h0
  have hcurve : IsMIntegralCurveOn γR (regVerticalVec α) (Set.Ioo a b) := by
    intro s hs
    have hval_ev : Subtype.val ∘ γR =ᶠ[𝓝 s] toComplexSurface α ∘ γ := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
      simp only [Function.comp_apply, hγR_apply u hu, regOf_val]
    have hto_md : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (toComplexSurface α ∘ γ) s :=
      ((contMDiff_toComplexSurface α).mdifferentiable one_ne_zero (γ s)).comp s (hγ_md s hs)
    have hγR_md : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) γR s :=
      (TauCeti.Manifold.mdifferentiableAt_subtype_val_comp_iff).mp
        (hto_md.congr_of_eventuallyEq hval_ev)
    have hderiv_eq : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γR s (1 : TangentSpace 𝓘(ℝ) s) =
        regVerticalVec α (γR s) := by
      have h1 : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γR s (1 : TangentSpace 𝓘(ℝ) s) =
          mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (toComplexSurface α ∘ γ) s (1 : TangentSpace 𝓘(ℝ) s) := by
        rw [← TauCeti.Manifold.mfderiv_subtype_val_comp_apply, hval_ev.mfderiv_eq]
        rfl
      have h2 : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (toComplexSurface α ∘ γ) s (1 : TangentSpace 𝓘(ℝ) s) =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α) (γ s)
            (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) γ s) := by
        have hc := mfderiv_comp (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ)) s
          ((contMDiff_toComplexSurface α).mdifferentiable one_ne_zero (γ s)) (hγ_md s hs)
        rw [TauCeti.Manifold.curveVelocity_apply]
        exact congrArg (fun L ↦ L (1 : TangentSpace 𝓘(ℝ) s)) hc
      have h3 : holomorphicRealCovector α.complexOneForm (toComplexSurface α (γ s))
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α) (γ s)
              (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) γ s)) =
          holomorphicRealCovector α.complexOneForm (toComplexSurface α (γ s))
            (complexVerticalVec α (toComplexSurface α (γ s))) := by
        rw [← complexCovector_eq_holomorphicRealCovector α, hγ_vel s hs,
          holomorphicRealCovector_complexVerticalVec α (hγ_reg s hs)]
      have h4 := holomorphicRealCovector_injective_of_notMem_range α (hγ_reg s hs) h3
      have h5 : regVerticalVec α (γR s) = complexVerticalVec α (toComplexSurface α (γ s)) := by
        rw [hγR_apply s hs]; rfl
      rw [h1, h2, h5]
      exact h4
    have hhas : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, ℂ) γR s (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γR s) :=
      hγR_md.hasMFDerivAt
    have hlin : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γR s =
        ContinuousLinearMap.toSpanSingleton ℝ (regVerticalVec α (γR s)) := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      let r : ℝ := v
      have hv : v = r • (1 : TangentSpace 𝓘(ℝ) s) := by
        change r = r * 1; exact (mul_one r).symm
      conv_lhs => rw [hv, map_smul]
      change r • mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γR s (1 : TangentSpace 𝓘(ℝ) s) =
        r • regVerticalVec α (γR s)
      exact congrArg (r • ·) hderiv_eq
    rw [hlin] at hhas
    exact hhas.hasMFDerivWithinAt
  have hsub := hcurve.subset_maximalIntegralCurveInterval h0 hγR0
  have heq := hcurve.eqOn_maximalIntegralCurve (contMDiff_regVerticalVec α) h0 hγR0
  intro s hs
  refine ⟨⟨hx₀, TauCeti.mem_flowDomain.mpr (hsub hs)⟩, ?_⟩
  rw [verticalFlow_of_notMem_range α s hx₀, TauCeti.flowOf_apply, heq hs, hγR_apply s hs,
    regOf_val, (toComplexSurface α).symm_apply_apply]

/-- In any regular `C^1` flat chart `Φ` whose derivative equals `α.complexCovector`, vertical flow
acts as vertical translation `z ↦ z + s * Complex.I`. -/
theorem verticalFlow_in_flatChart (α : TranslationStructure S₀ p₀ κ)
    (Φ : OpenPartialHomeomorph S₀ ℂ) (hreg : Φ.source ⊆ (Set.range p₀)ᶜ)
    (hcd_to : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Φ Φ.source)
    (hcd_inv : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Φ.symm Φ.target)
    (hderiv : ∀ y ∈ Φ.source, ∀ v : TangentSpace 𝓘(ℝ, ℂ) y,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ y v = α.complexCovector y v)
    {x : S₀} (hx : x ∈ Φ.source) {a b : ℝ} (h0 : (0 : ℝ) ∈ Set.Ioo a b)
    (hseg : ∀ s ∈ Set.Ioo a b, Φ x + (s : ℂ) * Complex.I ∈ Φ.target) :
    ∀ s ∈ Set.Ioo a b,
      (s, x) ∈ verticalFlowDomain α ∧
        verticalFlow α s x = Φ.symm (Φ x + (s : ℂ) * Complex.I) := by
  let line : ℝ → ℂ := fun s ↦ Φ x + (s : ℂ) * Complex.I
  let γ : ℝ → S₀ := fun s ↦ Φ.symm (line s)
  have hγ0 : γ 0 = x := by simp [γ, line, Φ.left_inv hx]
  have hline_cd : ContDiff ℝ 1 line :=
    contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)
  have hγ_src : ∀ s ∈ Set.Ioo a b, γ s ∈ Φ.source := fun s hs ↦ Φ.map_target (hseg s hs)
  have hγ_md : ∀ s ∈ Set.Ioo a b, MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) γ s := fun s hs ↦
    ((hcd_inv (line s) (hseg s hs)).contMDiffAt
      (Φ.open_target.mem_nhds (hseg s hs))).mdifferentiableAt one_ne_zero |>.comp s
      (hline_cd.contDiffAt.contMDiffAt.mdifferentiableAt one_ne_zero)
  have hγ_vel : ∀ s ∈ Set.Ioo a b,
      α.complexCovector (γ s) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) γ s) = Complex.I := by
    intro s hs
    rw [← hderiv (γ s) (hγ_src s hs), TauCeti.Manifold.curveVelocity_apply]
    have hΦ_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ (γ s) :=
      ((hcd_to (γ s) (hγ_src s hs)).contMDiffAt
        (Φ.open_source.mem_nhds (hγ_src s hs))).mdifferentiableAt one_ne_zero
    have hev : (Φ : S₀ → ℂ) ∘ γ =ᶠ[𝓝 s] line := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
      exact Φ.right_inv (hseg u hu)
    have hc := mfderiv_comp (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ)) s hΦ_md (hγ_md s hs)
    have h1 := congrArg (fun L ↦ L (1 : TangentSpace 𝓘(ℝ) s)) (hc.symm.trans hev.mfderiv_eq)
    simp only [ContinuousLinearMap.comp_apply] at h1
    have hder : HasDerivAt line Complex.I s := by
      have h1' : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
      have h2' := (h1'.mul_const Complex.I).const_add (Φ x)
      simpa only [one_mul] using h2'
    have hline_mf : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) line s (1 : TangentSpace 𝓘(ℝ) s) = Complex.I := by
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ line s 1 = Complex.I
      rw [hder.hasFDerivAt.fderiv]
      simp
    exact h1.trans hline_mf
  have hres := verticalFlow_eq_of_curve α h0 (fun s hs ↦ hreg (hγ_src s hs)) hγ_md hγ_vel
  intro s hs
  simpa [hγ0, γ, line] using hres s hs

/-- Marked `C^1` diffeomorphisms pulling back `α₂` to `α₁` conjugate `verticalFlow α₁` to
`verticalFlow α₂`. -/
theorem verticalFlow_diffeo_equivariant {α₁ α₂ : TranslationStructure S₀ p₀ κ}
    (f : S₀ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₀)
    (hfp : ∀ i : Fin m, f (p₀ i) = p₀ i)
    (hfω : ∀ (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x),
      α₂.realCovector (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) = α₁.realCovector x v)
    (s : ℝ) (x : S₀) :
    ((s, f x) ∈ verticalFlowDomain α₂ ↔ (s, x) ∈ verticalFlowDomain α₁) ∧
      verticalFlow α₂ s (f x) = f (verticalFlow α₁ s x) := by
  let _ : IsManifold 𝓘(ℝ, ℂ) ∞ (ComplexSurface α₁) :=
    isManifold_real_infty_of_complex_one (M := ComplexSurface α₁)
  let _ : IsManifold 𝓘(ℝ, ℂ) ∞ (ComplexSurface α₂) :=
    isManifold_real_infty_of_complex_one (M := ComplexSurface α₂)
  have hmem_range : ∀ y : S₀, f y ∈ Set.range p₀ ↔ y ∈ Set.range p₀ := fun y ↦ by
    constructor
    · rintro ⟨i, hi⟩; exact ⟨i, f.injective (hi.symm.trans (hfp i).symm) |>.symm⟩
    · rintro ⟨i, rfl⟩; exact ⟨i, (hfp i).symm⟩
  have hdir : ∀ (β₁ β₂ : TranslationStructure S₀ p₀ κ)
      (g : S₀ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₀),
      (∀ y : S₀, g y ∈ Set.range p₀ ↔ y ∈ Set.range p₀) →
      (∀ (y : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) y),
        β₂.realCovector (g y) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g y v) = β₁.realCovector y v) →
      ∀ (t : ℝ) (y : S₀), (t, y) ∈ verticalFlowDomain β₁ →
        (t, g y) ∈ verticalFlowDomain β₂ ∧ verticalFlow β₂ t (g y) = g (verticalFlow β₁ t y) := by
    intro β₁ β₂ g hg_range hgω t y ht
    let _ : IsManifold 𝓘(ℝ, ℂ) ∞ (ComplexSurface β₁) :=
      isManifold_real_infty_of_complex_one (M := ComplexSurface β₁)
    let _ : IsManifold 𝓘(ℝ, ℂ) 1 (RegularSurface β₁) :=
      (inferInstance : IsManifold 𝓘(ℝ, ℂ) ∞ (RegularSurface β₁)).of_le (by simp)
    obtain ⟨hy, ht'⟩ := ht
    have hI_open : IsOpen {u : ℝ | (u, y) ∈ verticalFlowDomain β₁} :=
      (isOpen_verticalFlowDomain β₁).preimage (continuous_id.prodMk continuous_const)
    have h0_mem : (0 : ℝ) ∈ {u : ℝ | (u, y) ∈ verticalFlowDomain β₁} :=
      zero_mem_verticalFlowDomain β₁ hy
    obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.mp hI_open 0 h0_mem
    obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.isOpen_iff.mp hI_open t ⟨hy, ht'⟩
    let a : ℝ := min 0 t - min ε₁ ε₂ / 2
    let b : ℝ := max 0 t + min ε₁ ε₂ / 2
    have hε_pos : 0 < min ε₁ ε₂ / 2 := half_pos (lt_min hε₁ hε₂)
    have h0_ab : (0 : ℝ) ∈ Set.Ioo a b :=
      ⟨by dsimp only [a]; linarith [min_le_left (0 : ℝ) t],
       by dsimp only [b]; linarith [le_max_left (0 : ℝ) t]⟩
    have ht_ab : t ∈ Set.Ioo a b :=
      ⟨by dsimp only [a]; linarith [min_le_right (0 : ℝ) t],
       by dsimp only [b]; linarith [le_max_right (0 : ℝ) t]⟩
    have hsub_dom : ∀ u ∈ Set.Ioo a b, (u, y) ∈ verticalFlowDomain β₁ := fun u hu ↦ by
      have ha' : min 0 t - min ε₁ ε₂ / 2 ∈ {v | (v, y) ∈ verticalFlowDomain β₁} := by
        rcases le_total 0 t with hle | hle
        · rw [min_eq_left hle]
          exact hball₁ (by
            rw [Metric.mem_ball, Real.dist_eq]
            have : |0 - min ε₁ ε₂ / 2 - 0| = min ε₁ ε₂ / 2 := by
              rw [sub_zero, zero_sub, abs_neg, abs_of_pos hε_pos]
            rw [this]; linarith [min_le_left ε₁ ε₂])
        · rw [min_eq_right hle]
          exact hball₂ (by
            rw [Metric.mem_ball, Real.dist_eq]
            have : |t - min ε₁ ε₂ / 2 - t| = min ε₁ ε₂ / 2 := by
              rw [sub_sub_cancel_left, abs_neg, abs_of_pos hε_pos]
            rw [this]; linarith [min_le_right ε₁ ε₂])
      have hb' : max 0 t + min ε₁ ε₂ / 2 ∈ {v | (v, y) ∈ verticalFlowDomain β₁} := by
        rcases le_total 0 t with hle | hle
        · rw [max_eq_right hle]
          exact hball₂ (by
            rw [Metric.mem_ball, Real.dist_eq]
            have : |t + min ε₁ ε₂ / 2 - t| = min ε₁ ε₂ / 2 := by
              rw [add_sub_cancel_left, abs_of_pos hε_pos]
            rw [this]; linarith [min_le_right ε₁ ε₂])
        · rw [max_eq_left hle]
          exact hball₁ (by
            rw [Metric.mem_ball, Real.dist_eq]
            have : |0 + min ε₁ ε₂ / 2 - 0| = min ε₁ ε₂ / 2 := by
              rw [zero_add, sub_zero, abs_of_pos hε_pos]
            rw [this]; linarith [min_le_left ε₁ ε₂])
      exact (ordConnected_verticalFlowDomain_slice β₁ y).out ha' hb' ⟨hu.1.le, hu.2.le⟩
    let γ : ℝ → S₀ := fun u ↦ g (verticalFlow β₁ u y)
    have hγ0 : γ 0 = g y := by simp [γ]
    have hγ_reg : ∀ u ∈ Set.Ioo a b, γ u ∉ Set.range p₀ := fun u _ ↦
      mt (hg_range _).mp (verticalFlow_notMem_range β₁ u hy)
    have hγ_md : ∀ u ∈ Set.Ioo a b, MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) γ u := fun u hu ↦ by
      have hflow_md : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun v ↦ verticalFlow β₁ v y) u :=
        (((contMDiffOn_verticalFlow β₁).contMDiffAt
          ((isOpen_verticalFlowDomain β₁).mem_nhds (hsub_dom u hu))).comp u
          (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt one_ne_zero
      exact (g.contMDiff.mdifferentiable one_ne_zero _).comp u hflow_md
    have hγ_vel : ∀ u ∈ Set.Ioo a b,
        β₂.complexCovector (γ u) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) γ u) = Complex.I := by
      intro u hu
      have hflow_md : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun v ↦ verticalFlow β₁ v y) u :=
        (((contMDiffOn_verticalFlow β₁).contMDiffAt
          ((isOpen_verticalFlowDomain β₁).mem_nhds (hsub_dom u hu))).comp u
          (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt one_ne_zero
      have hvel : TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) γ u =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (verticalFlow β₁ u y)
            (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) (fun v ↦ verticalFlow β₁ v y) u) := by
        rw [TauCeti.Manifold.curveVelocity_apply, TauCeti.Manifold.curveVelocity_apply]
        have hc := mfderiv_comp (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ)) u
          (g.contMDiff.mdifferentiable one_ne_zero (verticalFlow β₁ u y)) hflow_md
        exact congrArg (fun L ↦ L (1 : TangentSpace 𝓘(ℝ) u)) hc
      rw [hvel]
      have hcov : β₂.complexCovector (g (verticalFlow β₁ u y))
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (verticalFlow β₁ u y)
              (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) (fun v ↦ verticalFlow β₁ v y) u)) =
          β₁.complexCovector (verticalFlow β₁ u y)
            (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) (fun v ↦ verticalFlow β₁ v y) u) :=
        Complex.ext (congrFun (hgω _ _) 0) (congrFun (hgω _ _) 1)
      exact hcov.trans (complexCovector_curveVelocity_verticalFlow β₁ (hsub_dom u hu))
    have hres := verticalFlow_eq_of_curve β₂ h0_ab hγ_reg hγ_md hγ_vel t ht_ab
    simpa [hγ0, γ] using hres
  have hsymm_range : ∀ y : S₀, f.symm y ∈ Set.range p₀ ↔ y ∈ Set.range p₀ := fun y ↦ by
    simpa using (hmem_range (f.symm y)).symm
  have hsymm_ω : ∀ (y : S₀) (w : TangentSpace 𝓘(ℝ, ℂ) y),
      α₁.realCovector (f.symm y) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f.symm y w) = α₂.realCovector y w := by
    intro y w
    obtain ⟨z, rfl⟩ := f.surjective y
    have heq := hfω z (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f.symm (f z) w)
    rw [f.mfderiv_apply_mfderiv_symm_apply (by simp : (1 : WithTop ℕ∞) ≠ 0) z w] at heq
    have hz : f.symm (f z) = z := f.symm_apply_apply z
    exact (show α₁.realCovector (f.symm (f z)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f.symm (f z) w) =
      α₁.realCovector z (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f.symm (f z) w) by rw [hz]).trans heq.symm
  have hiff : (s, f x) ∈ verticalFlowDomain α₂ ↔ (s, x) ∈ verticalFlowDomain α₁ :=
    ⟨fun h ↦ by simpa using (hdir α₂ α₁ f.symm hsymm_range hsymm_ω s (f x) h).1,
      fun h ↦ (hdir α₁ α₂ f hmem_range hfω s x h).1⟩
  refine ⟨hiff, ?_⟩
  by_cases hs : (s, x) ∈ verticalFlowDomain α₁
  · exact (hdir α₁ α₂ f hmem_range hfω s x hs).2
  · have hs2 : (s, f x) ∉ verticalFlowDomain α₂ := mt hiff.mp hs
    by_cases hx : x ∉ Set.range p₀
    · have hfx : f x ∉ Set.range p₀ := mt (hmem_range x).mp hx
      have h1 : s ∉ maximalIntegralCurveInterval (regVerticalVec α₁) (regOf α₁ hx) :=
        fun h ↦ hs ⟨hx, TauCeti.mem_flowDomain.mpr h⟩
      have h2 : s ∉ maximalIntegralCurveInterval (regVerticalVec α₂) (regOf α₂ hfx) :=
        fun h ↦ hs2 ⟨hfx, TauCeti.mem_flowDomain.mpr h⟩
      rw [verticalFlow_of_notMem_range α₂ s hfx, verticalFlow_of_notMem_range α₁ s hx,
        TauCeti.flowOf_apply, TauCeti.flowOf_apply,
        maximalIntegralCurve_eq_of_not_mem h2, maximalIntegralCurve_eq_of_not_mem h1,
        regOf_val, regOf_val, (toComplexSurface α₂).symm_apply_apply,
        (toComplexSurface α₁).symm_apply_apply]
    · have hfx : ¬ (f x ∉ Set.range p₀) := by simpa [hmem_range x] using hx
      simp only [verticalFlow, dite_eq_right hx, dite_eq_right hfx]

/-- Under a diagonal geodesic deformation `sl2Geodesic t = diag(e^t, e^{-t})`, the vertical flow
accelerates by `Real.exp t`: `verticalFlow α₂ s x = verticalFlow α₁ (Real.exp t * s) x`. -/
theorem verticalFlow_linearDeform_diag {α₁ α₂ : TranslationStructure S₀ p₀ κ} {t : ℝ}
    (hdef : α₁.IsLinearlyDeformedBy (sl2Geodesic t).1 α₂) (s : ℝ) (x : S₀) :
    ((s, x) ∈ verticalFlowDomain α₂ ↔ (Real.exp t * s, x) ∈ verticalFlowDomain α₁) ∧
      verticalFlow α₂ s x = verticalFlow α₁ (Real.exp t * s) x := by
  have hcov_rel : ∀ (y : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) y),
      (α₂.complexCovector y v).re = Real.exp t * (α₁.complexCovector y v).re ∧
      (α₂.complexCovector y v).im = Real.exp (-t) * (α₁.complexCovector y v).im := fun y v ↦ by
    have h0 := congrFun (hdef y v) 0
    have h1 := congrFun (hdef y v) 1
    simp only [TranslationStructure.realCovector_zero, TranslationStructure.realCovector_one,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, sl2Geodesic_apply, Fin.isValue, true_and,
      zero_ne_one, one_ne_zero, false_and, ↓reduceIte, zero_mul, add_zero, zero_add] at h0 h1
    exact ⟨h0, h1⟩
  have hdir : ∀ (β₁ β₂ : TranslationStructure S₀ p₀ κ) (r : ℝ),
      (∀ (y : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) y),
        (β₂.complexCovector y v).re = Real.exp r * (β₁.complexCovector y v).re ∧
        (β₂.complexCovector y v).im = Real.exp (-r) * (β₁.complexCovector y v).im) →
      ∀ (u : ℝ) (y : S₀), (Real.exp r * u, y) ∈ verticalFlowDomain β₁ →
        (u, y) ∈ verticalFlowDomain β₂ ∧
          verticalFlow β₂ u y = verticalFlow β₁ (Real.exp r * u) y := by
    intro β₁ β₂ r hrel u y hu
    obtain ⟨hy, hu'⟩ := hu
    have hI_open : IsOpen {v : ℝ | (v, y) ∈ verticalFlowDomain β₁} :=
      (isOpen_verticalFlowDomain β₁).preimage (continuous_id.prodMk continuous_const)
    have h0_mem : (0 : ℝ) ∈ {v : ℝ | (v, y) ∈ verticalFlowDomain β₁} :=
      zero_mem_verticalFlowDomain β₁ hy
    obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.mp hI_open 0 h0_mem
    obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.isOpen_iff.mp hI_open (Real.exp r * u) ⟨hy, hu'⟩
    let δ : ℝ := Real.exp (-r) * (min ε₁ ε₂ / 2)
    have hδ_pos : 0 < δ := mul_pos (Real.exp_pos _) (half_pos (lt_min hε₁ hε₂))
    let a : ℝ := min 0 u - δ
    let b : ℝ := max 0 u + δ
    have h0_ab : (0 : ℝ) ∈ Set.Ioo a b :=
      ⟨by dsimp only [a]; linarith [min_le_left (0 : ℝ) u],
       by dsimp only [b]; linarith [le_max_left (0 : ℝ) u]⟩
    have hu_ab : u ∈ Set.Ioo a b :=
      ⟨by dsimp only [a]; linarith [min_le_right (0 : ℝ) u],
       by dsimp only [b]; linarith [le_max_right (0 : ℝ) u]⟩
    have hsub_dom : ∀ v ∈ Set.Ioo a b, (Real.exp r * v, y) ∈ verticalFlowDomain β₁ := fun v hv ↦ by
      have hexp_δ : Real.exp r * δ = min ε₁ ε₂ / 2 := by
        dsimp only [δ]; rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      have ha' : Real.exp r * a ∈ {w | (w, y) ∈ verticalFlowDomain β₁} := by
        have hcalc : Real.exp r * a = min 0 (Real.exp r * u) - min ε₁ ε₂ / 2 := by
          dsimp only [a]; rw [mul_sub, hexp_δ, mul_min_of_nonneg _ _ (Real.exp_pos r).le, mul_zero]
        rw [hcalc]
        rcases le_total 0 (Real.exp r * u) with hle | hle
        · rw [min_eq_left hle]
          exact hball₁ (by
            rw [Metric.mem_ball, Real.dist_eq, zero_sub, sub_zero, abs_neg,
              abs_of_pos (half_pos (lt_min hε₁ hε₂))]
            linarith [min_le_left ε₁ ε₂])
        · rw [min_eq_right hle]
          exact hball₂ (by
            rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg,
              abs_of_pos (half_pos (lt_min hε₁ hε₂))]
            linarith [min_le_right ε₁ ε₂])
      have hb' : Real.exp r * b ∈ {w | (w, y) ∈ verticalFlowDomain β₁} := by
        have hcalc : Real.exp r * b = max 0 (Real.exp r * u) + min ε₁ ε₂ / 2 := by
          dsimp only [b]; rw [mul_add, hexp_δ, mul_max_of_nonneg _ _ (Real.exp_pos r).le, mul_zero]
        rw [hcalc]
        rcases le_total 0 (Real.exp r * u) with hle | hle
        · rw [max_eq_right hle]
          exact hball₂ (by
            rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left,
              abs_of_pos (half_pos (lt_min hε₁ hε₂))]
            linarith [min_le_right ε₁ ε₂])
        · rw [max_eq_left hle]
          exact hball₁ (by
            rw [Metric.mem_ball, Real.dist_eq, zero_add, sub_zero,
              abs_of_pos (half_pos (lt_min hε₁ hε₂))]
            linarith [min_le_left ε₁ ε₂])
      exact (ordConnected_verticalFlowDomain_slice β₁ y).out ha' hb'
        ⟨mul_le_mul_of_nonneg_left hv.1.le (Real.exp_pos r).le,
         mul_le_mul_of_nonneg_left hv.2.le (Real.exp_pos r).le⟩
    let γ : ℝ → S₀ := fun v ↦ verticalFlow β₁ (Real.exp r * v) y
    have hγ0 : γ 0 = y := by simp [γ]
    have hγ_reg : ∀ v ∈ Set.Ioo a b, γ v ∉ Set.range p₀ := fun v _ ↦
      verticalFlow_notMem_range β₁ (Real.exp r * v) hy
    have hscale_md : ∀ v : ℝ, MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (fun w : ℝ ↦ Real.exp r * w) v :=
      fun v ↦ (contDiff_const.mul contDiff_id).contDiffAt.contMDiffAt.mdifferentiableAt one_ne_zero
    have hγ_md : ∀ v ∈ Set.Ioo a b, MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) γ v := fun v hv ↦ by
      have hflow_md : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun w ↦ verticalFlow β₁ w y)
          (Real.exp r * v) :=
        (((contMDiffOn_verticalFlow β₁).contMDiffAt
          ((isOpen_verticalFlowDomain β₁).mem_nhds (hsub_dom v hv))).comp (Real.exp r * v)
          (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt one_ne_zero
      exact hflow_md.comp v (hscale_md v)
    have hγ_vel : ∀ v ∈ Set.Ioo a b,
        β₂.complexCovector (γ v) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) γ v) = Complex.I := by
      intro v hv
      have hflow_md : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun w ↦ verticalFlow β₁ w y)
          (Real.exp r * v) :=
        (((contMDiffOn_verticalFlow β₁).contMDiffAt
          ((isOpen_verticalFlowDomain β₁).mem_nhds (hsub_dom v hv))).comp (Real.exp r * v)
          (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt one_ne_zero
      have hvel : TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) γ v =
          Real.exp r • TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) (fun w ↦ verticalFlow β₁ w y)
            (Real.exp r * v) := by
        rw [TauCeti.Manifold.curveVelocity_apply, TauCeti.Manifold.curveVelocity_apply]
        have hc := mfderiv_comp (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) (I'' := 𝓘(ℝ, ℂ)) v hflow_md (hscale_md v)
        have h1 : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ v (1 : TangentSpace 𝓘(ℝ) v) =
            mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun w ↦ verticalFlow β₁ w y) (Real.exp r * v)
              (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun w : ℝ ↦ Real.exp r * w) v (1 : TangentSpace 𝓘(ℝ) v)) :=
          congrArg (fun L ↦ L (1 : TangentSpace 𝓘(ℝ) v)) hc
        have hder : mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun w : ℝ ↦ Real.exp r * w) v (1 : TangentSpace 𝓘(ℝ) v) =
            (Real.exp r : TangentSpace 𝓘(ℝ) (Real.exp r * v)) := by
          rw [mfderiv_eq_fderiv]
          have hd : HasDerivAt (fun w : ℝ ↦ Real.exp r * w) (Real.exp r) v := by
            simpa using (hasDerivAt_id v).const_mul (Real.exp r)
          change fderiv ℝ (fun w : ℝ ↦ Real.exp r * w) v 1 = Real.exp r
          rw [hd.hasFDerivAt.fderiv]; simp
        have hsmul : (Real.exp r : TangentSpace 𝓘(ℝ) (Real.exp r * v)) =
            Real.exp r • (1 : TangentSpace 𝓘(ℝ) (Real.exp r * v)) := by
          change Real.exp r = Real.exp r * 1; exact (mul_one _).symm
        refine h1.trans ?_
        exact (congrArg _ hder).trans ((congrArg _ hsmul).trans (map_smul _ _ _))
      rw [hvel]
      have hcov1 := complexCovector_curveVelocity_verticalFlow β₁ (hsub_dom v hv)
      have hcov_smul : β₁.complexCovector (γ v)
          (Real.exp r • TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) (fun w ↦ verticalFlow β₁ w y)
            (Real.exp r * v)) = (Real.exp r : ℂ) * Complex.I := by
        rw [complexCovector_eq_holomorphicRealCovector, map_smul, map_smul,
          ← complexCovector_eq_holomorphicRealCovector, hcov1, Complex.real_smul]
      obtain ⟨hre, him⟩ := hrel (γ v) (Real.exp r •
        TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) (fun w ↦ verticalFlow β₁ w y) (Real.exp r * v))
      apply Complex.ext
      · rw [hre, hcov_smul]; simp
      · rw [him, hcov_smul]
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_one, mul_zero, add_zero, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hres := verticalFlow_eq_of_curve β₂ h0_ab hγ_reg hγ_md hγ_vel u hu_ab
    simpa [hγ0, γ] using hres
  have hcov_inv : ∀ (y : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) y),
      (α₁.complexCovector y v).re = Real.exp (-t) * (α₂.complexCovector y v).re ∧
      (α₁.complexCovector y v).im = Real.exp (-(-t)) * (α₂.complexCovector y v).im := fun y v ↦ by
    obtain ⟨hre, him⟩ := hcov_rel y v
    refine ⟨?_, ?_⟩
    · rw [hre, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    · rw [neg_neg, him, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hiff : (s, x) ∈ verticalFlowDomain α₂ ↔ (Real.exp t * s, x) ∈ verticalFlowDomain α₁ :=
    ⟨fun h ↦ by
      have h' : (Real.exp (-t) * (Real.exp t * s), x) ∈ verticalFlowDomain α₂ := by
        rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      exact (hdir α₂ α₁ (-t) hcov_inv (Real.exp t * s) x h').1,
     fun h ↦ (hdir α₁ α₂ t hcov_rel s x h).1⟩
  refine ⟨hiff, ?_⟩
  by_cases hs : (Real.exp t * s, x) ∈ verticalFlowDomain α₁
  · exact (hdir α₁ α₂ t hcov_rel s x hs).2
  · have hs2 : (s, x) ∉ verticalFlowDomain α₂ := mt hiff.mp hs
    by_cases hx : x ∉ Set.range p₀
    · have h1 : Real.exp t * s ∉ maximalIntegralCurveInterval (regVerticalVec α₁) (regOf α₁ hx) :=
        fun h ↦ hs ⟨hx, TauCeti.mem_flowDomain.mpr h⟩
      have h2 : s ∉ maximalIntegralCurveInterval (regVerticalVec α₂) (regOf α₂ hx) :=
        fun h ↦ hs2 ⟨hx, TauCeti.mem_flowDomain.mpr h⟩
      rw [verticalFlow_of_notMem_range α₂ s hx, verticalFlow_of_notMem_range α₁ (Real.exp t * s) hx,
        TauCeti.flowOf_apply, TauCeti.flowOf_apply,
        maximalIntegralCurve_eq_of_not_mem h2, maximalIntegralCurve_eq_of_not_mem h1,
        regOf_val, regOf_val, (toComplexSurface α₂).symm_apply_apply,
        (toComplexSurface α₁).symm_apply_apply]
    · simp only [verticalFlow, dite_eq_right hx]

end MaximalVerticalFlow

/-! ### 2. Local homeomorphisms and local flow-invariance -/

section LocalInvariance

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀]
  {m : ℕ} {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- The time-`s` vertical flow as an `OpenPartialHomeomorph` between the open time-`s` and
time-`-s` domain slices. -/
def verticalFlowLocalHomeo (α : TranslationStructure S₀ p₀ κ) (s : ℝ) :
    OpenPartialHomeomorph S₀ S₀ where
  toFun := verticalFlow α s
  invFun := verticalFlow α (-s)
  source := {x : S₀ | (s, x) ∈ verticalFlowDomain α}
  target := {x : S₀ | (-s, x) ∈ verticalFlowDomain α}
  map_source' := fun _ hx ↦ neg_mem_verticalFlowDomain α hx
  map_target' := fun _ hy ↦ by
    have h := neg_mem_verticalFlowDomain α hy
    rwa [neg_neg] at h
  left_inv' := fun _ hx ↦ verticalFlow_neg_verticalFlow α hx
  right_inv' := fun _ hy ↦ by
    have h := verticalFlow_neg_verticalFlow α hy
    rwa [neg_neg] at h
  open_source := (isOpen_verticalFlowDomain α).preimage (continuous_const.prodMk continuous_id)
  open_target := (isOpen_verticalFlowDomain α).preimage (continuous_const.prodMk continuous_id)
  continuousOn_toFun :=
    (continuousOn_verticalFlow α).comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hx ↦ hx
  continuousOn_invFun :=
    (continuousOn_verticalFlow α).comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hy ↦ hy

/-- Measurability of the image of a measurable subset of the time-`s` vertical flow domain. -/
theorem measurableSet_image_verticalFlow [MeasurableSpace S₀] [BorelSpace S₀]
    (α : TranslationStructure S₀ p₀ κ) (s : ℝ) {A : Set S₀} (hA : MeasurableSet A)
    (hdom : ∀ x ∈ A, (s, x) ∈ verticalFlowDomain α) :
    MeasurableSet (verticalFlow α s '' A) := by
  let e := verticalFlowLocalHomeo α s
  have hsub : A ⊆ e.source := hdom
  have himg : verticalFlow α s '' A = e.target ∩ e.invFun ⁻¹' A := by
    ext y
    constructor
    · rintro ⟨x, hxA, rfl⟩
      refine ⟨e.map_source (hsub hxA), ?_⟩
      change e.symm (e x) ∈ A
      rwa [e.left_inv (hsub hxA)]
    · rintro ⟨hyT, hyA⟩
      exact ⟨e.invFun y, hyA, e.right_inv hyT⟩
  rw [himg]
  have hmeas_sub : MeasurableSet {y : e.target | e.invFun y.1 ∈ A} :=
    hA.preimage e.continuousOn_invFun.domRestrict.measurable
  have heq : e.target ∩ e.invFun ⁻¹' A = Subtype.val '' {y : e.target | e.invFun y.1 ∈ A} := by
    ext y; simp [and_comm]
  rw [heq]
  exact (MeasurableEmbedding.subtype_coe e.open_target.measurableSet).measurableSet_image.mpr
    hmeas_sub

/-- For a regular point `x ∉ Set.range p₀`, small vertical flows preserve `α.complexCovector`. -/
private theorem complexCovector_mfderiv_verticalFlow_small (α : TranslationStructure S₀ p₀ κ)
    {x₀ : S₀} (hx₀ : x₀ ∉ Set.range p₀) :
    ∃ r > 0, ∀ u ∈ Set.Ioo (-r) r, (u, x₀) ∈ verticalFlowDomain α ∧
      ∀ v : TangentSpace 𝓘(ℝ, ℂ) x₀,
        α.complexCovector (verticalFlow α u x₀)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (verticalFlow α u) x₀ v) = α.complexCovector x₀ v := by
  let _ : MeasurableSpace S₀ := borel S₀
  let _ : BorelSpace S₀ := ⟨rfl⟩
  obtain ⟨Φ, R, hR_pos, hx₀Φ, hΦx₀, hreg, hΦ_tgt, hΦ_cd, hΦs_cd, hΦ_der, _⟩ :=
    exists_flatChart α hx₀
  have hΦs_cd' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Φ.symm Φ.target := hΦ_tgt.symm ▸ hΦs_cd
  have hΦ_der' : ∀ x ∈ Φ.source, ∀ v : TangentSpace 𝓘(ℝ, ℂ) x,
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (Φ x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ x v) =
        α.complexCovector x v := hΦ_der
  refine ⟨R / 2, half_pos hR_pos, fun u hu ↦ ?_⟩
  have hmem_ball : ∀ z ∈ Metric.ball (0 : ℂ) (R / 2), ∀ w ∈ Set.Ioo (-(R / 2)) (R / 2),
      z + (w : ℂ) * Complex.I ∈ Φ.target := fun z hz w hw ↦ by
    rw [hΦ_tgt, Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hnorm : ‖z + (w : ℂ) * Complex.I‖ ≤ ‖z‖ + ‖(w : ℂ) * Complex.I‖ := norm_add_le _ _
    have hw_norm : ‖(w : ℂ) * Complex.I‖ < R / 2 := by
      rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_lt]
      exact hw
    linarith
  have hU_open : IsOpen (Φ.source ∩ Φ ⁻¹' Metric.ball (0 : ℂ) (R / 2)) :=
    Φ.continuousOn.isOpen_inter_preimage Φ.open_source Metric.isOpen_ball
  have hx₀U : x₀ ∈ Φ.source ∩ Φ ⁻¹' Metric.ball (0 : ℂ) (R / 2) :=
    ⟨hx₀Φ, by rw [Set.mem_preimage, hΦx₀]; exact Metric.mem_ball_self (half_pos hR_pos)⟩
  have h0 : (0 : ℝ) ∈ Set.Ioo (-(R / 2)) (R / 2) :=
    ⟨neg_lt_zero.mpr (half_pos hR_pos), half_pos hR_pos⟩
  have hflat_y : ∀ y ∈ Φ.source ∩ Φ ⁻¹' Metric.ball (0 : ℂ) (R / 2),
      (u, y) ∈ verticalFlowDomain α ∧ Φ (verticalFlow α u y) = Φ y + (u : ℂ) * Complex.I := by
    intro y hy
    have hseg : ∀ w ∈ Set.Ioo (-(R / 2)) (R / 2), Φ y + (w : ℂ) * Complex.I ∈ Φ.target :=
      fun w hw ↦ hmem_ball (Φ y) hy.2 w hw
    have hres := verticalFlow_in_flatChart α Φ hreg hΦ_cd hΦs_cd' hΦ_der' hy.1 h0 hseg u hu
    exact ⟨hres.1, by rw [hres.2, Φ.right_inv (hseg u hu)]⟩
  refine ⟨(hflat_y x₀ hx₀U).1, fun v ↦ ?_⟩
  have hev : Φ ∘ verticalFlow α u =ᶠ[𝓝 x₀] fun y ↦ Φ y + (u : ℂ) * Complex.I := by
    filter_upwards [hU_open.mem_nhds hx₀U] with y hy; exact (hflat_y y hy).2
  have hfl_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (verticalFlow α u) x₀ :=
    (((contMDiffOn_verticalFlow α).contMDiffAt
      ((isOpen_verticalFlowDomain α).mem_nhds (hflat_y x₀ hx₀U).1)).comp x₀
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt one_ne_zero
  have hux₀Φ : verticalFlow α u x₀ ∈ Φ.source := by
    have hseg : ∀ w ∈ Set.Ioo (-(R / 2)) (R / 2), Φ x₀ + (w : ℂ) * Complex.I ∈ Φ.target :=
      fun w hw ↦ hmem_ball (Φ x₀) (by rw [hΦx₀]; exact Metric.mem_ball_self (half_pos hR_pos)) w hw
    rw [(verticalFlow_in_flatChart α Φ hreg hΦ_cd hΦs_cd' hΦ_der' hx₀Φ h0 hseg u hu).2]
    exact Φ.map_target (hseg u hu)
  have hΦ_md_ux₀ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ (verticalFlow α u x₀) :=
    (hΦ_cd.contMDiffAt (Φ.open_source.mem_nhds hux₀Φ)).mdifferentiableAt one_ne_zero
  have hΦ_md_x₀ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ x₀ :=
    (hΦ_cd.contMDiffAt (Φ.open_source.mem_nhds hx₀Φ)).mdifferentiableAt one_ne_zero
  have hc1 := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ)) x₀ hΦ_md_ux₀ hfl_md
  have hadd_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (fun z : ℂ ↦ z + (u : ℂ) * Complex.I) (Φ x₀) :=
    (contDiff_id.add contDiff_const).contDiffAt.contMDiffAt.mdifferentiableAt one_ne_zero
  have hc2 := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ)) x₀ hadd_md hΦ_md_x₀
  have hadd_id : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ ↦ z + (u : ℂ) * Complex.I) (Φ x₀) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℂ) (Φ x₀)) := by
    rw [mfderiv_eq_fderiv]; ext w
    let w' : ℂ := w
    change fderiv ℝ (fun z : ℂ ↦ id z + (u : ℂ) * Complex.I) (Φ x₀) w' = w'
    rw [((hasFDerivAt_id (Φ x₀)).add_const ((u : ℂ) * Complex.I)).fderiv]; rfl
  have hmf : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ (verticalFlow α u x₀)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (verticalFlow α u) x₀ v) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ x₀ v := by
    have h1 := congrArg (fun L ↦ L v) (hc1.symm.trans (hev.mfderiv_eq.trans hc2))
    simp only [ContinuousLinearMap.comp_apply, hadd_id] at h1
    exact h1
  rw [← hΦ_der (verticalFlow α u x₀) hux₀Φ, ← hΦ_der x₀ hx₀Φ]
  exact hmf

/-- For any `(s, x) ∈ verticalFlowDomain α`, the derivative of `verticalFlow α s` preserves
`α.complexCovector`. -/
theorem complexCovector_mfderiv_verticalFlow (α : TranslationStructure S₀ p₀ κ) {s : ℝ} {x : S₀}
    (hs : (s, x) ∈ verticalFlowDomain α) (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    α.complexCovector (verticalFlow α s x)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (verticalFlow α s) x v) = α.complexCovector x v := by
  let I : Set ℝ := {u : ℝ | (u, x) ∈ verticalFlowDomain α}
  have hI_conn : IsPreconnected I := (ordConnected_verticalFlowDomain_slice α x).isPreconnected
  have h0_mem : (0 : ℝ) ∈ I := zero_mem_verticalFlowDomain α hs.1
  let F : ℝ → ℂ := fun u ↦
    α.complexCovector (verticalFlow α u x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (verticalFlow α u) x v)
  have hloc : IsLocallyConstant (I.domRestrict F) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro ⟨u, hu⟩
    have hy_reg : verticalFlow α u x ∉ Set.range p₀ := verticalFlow_notMem_range α u hu.1
    obtain ⟨r, hr_pos, hr⟩ := complexCovector_mfderiv_verticalFlow_small α hy_reg
    filter_upwards [continuous_subtype_val.continuousAt (Metric.ball_mem_nhds u hr_pos)]
      with ⟨w, hw⟩ hwu
    have hwu_Ioo : w - u ∈ Set.Ioo (-r) r :=
      abs_lt.mp (by simpa [Metric.mem_ball, Real.dist_eq] using hwu)
    have hdom_wu : (w - u, verticalFlow α u x) ∈ verticalFlowDomain α := (hr (w - u) hwu_Ioo).1
    have hopen_u : IsOpen {z : S₀ | (u, z) ∈ verticalFlowDomain α} :=
      (isOpen_verticalFlowDomain α).preimage (continuous_const.prodMk continuous_id)
    have hopen_wu : IsOpen {z : S₀ | (w - u, z) ∈ verticalFlowDomain α} :=
      (isOpen_verticalFlowDomain α).preimage (continuous_const.prodMk continuous_id)
    have hcont_u : ContinuousAt (verticalFlow α u) x :=
      ((continuousOn_verticalFlow α).continuousAt
        ((isOpen_verticalFlowDomain α).mem_nhds hu)).comp
        (continuousAt_const.prodMk continuousAt_id)
    have hev_comp : verticalFlow α w =ᶠ[𝓝 x] verticalFlow α (w - u) ∘ verticalFlow α u := by
      filter_upwards [hopen_u.mem_nhds hu, hcont_u.preimage_mem_nhds (hopen_wu.mem_nhds hdom_wu)]
        with z hzu hzwu
      have hadd := (verticalFlow_add α hzu hzwu).2
      simpa only [Function.comp_apply, add_sub_cancel] using hadd.symm
    have hmd_u : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (verticalFlow α u) x :=
      (((contMDiffOn_verticalFlow α).contMDiffAt
        ((isOpen_verticalFlowDomain α).mem_nhds hu)).comp x
        (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt one_ne_zero
    have hmd_wu : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (verticalFlow α (w - u))
        (verticalFlow α u x) :=
      (((contMDiffOn_verticalFlow α).contMDiffAt
        ((isOpen_verticalFlowDomain α).mem_nhds hdom_wu)).comp (verticalFlow α u x)
        (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt one_ne_zero
    have hc := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ)) x hmd_wu hmd_u
    have hpt : verticalFlow α w x = verticalFlow α (w - u) (verticalFlow α u x) := by
      simpa only [add_sub_cancel] using (verticalFlow_add α hu hdom_wu).2.symm
    have hmf_eq : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (verticalFlow α w) x v =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (verticalFlow α (w - u)) (verticalFlow α u x)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (verticalFlow α u) x v) :=
      congrArg (fun L ↦ L v) (hev_comp.mfderiv_eq.trans hc)
    change F w = F u
    simp only [F]
    have h1 : α.complexCovector (verticalFlow α w x)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (verticalFlow α w) x v) =
        α.complexCovector (verticalFlow α (w - u) (verticalFlow α u x))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (verticalFlow α (w - u)) (verticalFlow α u x)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (verticalFlow α u) x v)) := by
      rw [← hmf_eq]; exact hpt ▸ rfl
    rw [h1]
    exact (hr (w - u) hwu_Ioo).2 _
  have _ : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp hI_conn
  have hFs0 : F s = F 0 :=
    hloc.apply_eq_of_isPreconnected isPreconnected_univ
      (Set.mem_univ (⟨s, hs⟩ : I)) (Set.mem_univ (⟨0, h0_mem⟩ : I))
  have hF0 : F 0 = α.complexCovector x v := by
    have h0eq : verticalFlow α 0 = id := funext (verticalFlow_zero α)
    dsimp only [F]
    rw [h0eq, mfderiv_id]
    rfl
  exact hFs0.trans hF0

/-- A Borel measure `σ` on `S₀` is **locally vertical-flow-invariant** for `α` if every time-`s`
vertical flow preserves the `σ`-measure of every measurable subset of its domain. -/
def IsLocalVerticalFlowInvariant [MeasurableSpace S₀]
    (α : TranslationStructure S₀ p₀ κ) (σ : Measure S₀) : Prop :=
  ∀ (s : ℝ) {A : Set S₀}, MeasurableSet A →
    (∀ x ∈ A, (s, x) ∈ verticalFlowDomain α) →
    σ (verticalFlow α s '' A) = σ A

/-- The translation area measure `areaMeasure α` is locally vertical-flow-invariant. -/
theorem isLocalVerticalFlowInvariant_areaMeasure [MeasurableSpace S₀] [BorelSpace S₀]
    (α : TranslationStructure S₀ p₀ κ) :
    IsLocalVerticalFlowInvariant α (areaMeasure α) := by
  let _ : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
  let _ : SecondCountableTopology S₀ := ChartedSpace.secondCountable_of_sigmaCompact ℂ S₀
  intro s A hA hdom
  rw [areaMeasure_eq_baseAreaForm_measure α]
  let φ := baseAreaForm α
  let e := verticalFlowLocalHomeo α s
  have hA_sub : A ⊆ e.source := hdom
  have hpull : ∀ x ∈ e.source,
      TauCeti.mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (verticalFlow α s) φ x = φ x := by
    intro x hx
    ext w
    have hw : w = ![w 0, w 1] := by ext i; fin_cases i <;> rfl
    rw [hw, TauCeti.mpullback_apply]
    have hcomp : (fun i ↦ mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (verticalFlow α s) x (![w 0, w 1] i)) =
        ![mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (verticalFlow α s) x (w 0),
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (verticalFlow α s) x (w 1)] := by
      ext i; fin_cases i <;> rfl
    rw [hcomp, baseAreaForm_apply_pair, baseAreaForm_apply_pair]
    have hc0 := complexCovector_mfderiv_verticalFlow α hx (w 0)
    have hc1 := complexCovector_mfderiv_verticalFlow α hx (w 1)
    have hre0 : α.realCovector (verticalFlow α s x)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (verticalFlow α s) x (w 0)) 0 =
        α.realCovector x (w 0) 0 := congrArg Complex.re hc0
    have him0 : α.realCovector (verticalFlow α s x)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (verticalFlow α s) x (w 0)) 1 =
        α.realCovector x (w 0) 1 := congrArg Complex.im hc0
    have hre1 : α.realCovector (verticalFlow α s x)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (verticalFlow α s) x (w 1)) 0 =
        α.realCovector x (w 1) 0 := congrArg Complex.re hc1
    have him1 : α.realCovector (verticalFlow α s x)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (verticalFlow α s) x (w 1)) 1 =
        α.realCovector x (w 1) 1 := congrArg Complex.im hc1
    rw [hre0, him0, hre1, him1]
  have hpiece : ∀ (y : S₀) (B : Set S₀), MeasurableSet B → B ⊆ e.source →
      B ⊆ (extChartAt 𝓘(ℝ, ℂ) y).source ∩
          verticalFlow α s ⁻¹' (extChartAt 𝓘(ℝ, ℂ) (verticalFlow α s y)).source →
      φ.measure (verticalFlow α s '' B) = φ.measure B := by
    intro y B hB hBdom hBsub
    have hBimg_meas : MeasurableSet (verticalFlow α s '' B) :=
      measurableSet_image_verticalFlow α s hB hBdom
    have hBimg_sub : verticalFlow α s '' B ⊆ (extChartAt 𝓘(ℝ, ℂ) (verticalFlow α s y)).source :=
      Set.image_subset_iff.mpr (hBsub.trans Set.inter_subset_right)
    have hmd_B : ∀ x ∈ B, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (verticalFlow α s) x := fun x hx ↦
      (((contMDiffOn_verticalFlow α).contMDiffAt
        ((isOpen_verticalFlowDomain α).mem_nhds (hBdom hx))).comp x
        (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt one_ne_zero
    let b := Module.finBasisOfFinrankEq ℝ ℂ Complex.finrank_real_complex
    have hinj_B : Set.InjOn (verticalFlow α s) B := e.injOn.mono hBdom
    have hcov := φ.setLIntegral_ofReal_abs_inChartAt_mpullback b
      (ContinuousLinearEquiv.refl ℝ ℂ) hinj_B hmd_B hB.isChartMeasurable hBsub
      b.addHaar
    have hb_eq : b.map (ContinuousLinearEquiv.refl ℝ ℂ).toLinearEquiv = b := by ext i; simp
    have hmap_eq : b.addHaar.map (ContinuousLinearEquiv.refl ℝ ℂ) = b.addHaar := Measure.map_id
    rw [hb_eq, hmap_eq] at hcov
    rw [φ.measure_apply_of_subset hBimg_meas hBimg_sub,
      φ.measure_apply_of_subset hB (hBsub.trans Set.inter_subset_left), ← hcov]
    refine setLIntegral_congr_fun (hB.image_extChartAt y (hBsub.trans Set.inter_subset_left))
      fun z hz ↦ ?_
    obtain ⟨x, hxB, rfl⟩ := hz
    have hsymm : (extChartAt 𝓘(ℝ, ℂ) y).symm (extChartAt 𝓘(ℝ, ℂ) y x) = x :=
      (extChartAt 𝓘(ℝ, ℂ) y).left_inv (hBsub hxB).1
    have hpull_pt := hpull ((extChartAt 𝓘(ℝ, ℂ) y).symm (extChartAt 𝓘(ℝ, ℂ) y x))
      (hsymm.symm ▸ hBdom hxB)
    simp only [TauCeti.RoughForm.inChartAt_apply, hpull_pt]; rfl
  let U : S₀ → Set S₀ := fun y ↦
    e.source ∩ (extChartAt 𝓘(ℝ, ℂ) y).source ∩
      verticalFlow α s ⁻¹' (extChartAt 𝓘(ℝ, ℂ) (verticalFlow α s y)).source
  have hU_open : ∀ y, IsOpen (U y) := fun y ↦ by
    have h1 : IsOpen (e.source ∩ (extChartAt 𝓘(ℝ, ℂ) y).source) :=
      e.open_source.inter (isOpen_extChartAt_source y)
    have h2 : IsOpen (e.source ∩
        verticalFlow α s ⁻¹' (extChartAt 𝓘(ℝ, ℂ) (verticalFlow α s y)).source) :=
      e.continuousOn_toFun.isOpen_inter_preimage e.open_source
        (isOpen_extChartAt_source (verticalFlow α s y))
    have heq : U y = (e.source ∩ (extChartAt 𝓘(ℝ, ℂ) y).source) ∩
        (e.source ∩ verticalFlow α s ⁻¹' (extChartAt 𝓘(ℝ, ℂ) (verticalFlow α s y)).source) := by
      ext z; simp only [U, Set.mem_inter_iff]; tauto
    rw [heq]; exact h1.inter h2
  have hU_cover : (⋃ y : e.source, U y.1) = e.source := by
    ext z; simp only [Set.mem_iUnion]
    exact ⟨fun ⟨_, hz⟩ ↦ hz.1.1, fun hz ↦
      ⟨⟨z, hz⟩, ⟨⟨hz, mem_extChartAt_source z⟩, mem_extChartAt_source (verticalFlow α s z)⟩⟩⟩
  obtain ⟨t, ht_cnt, ht_cov⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun y : e.source ↦ U y.1) (fun y ↦ hU_open y.1)
  have ht_eq : (⋃ y ∈ t, U y.1) = e.source := ht_cov.trans hU_cover
  by_cases hte : t.Nonempty
  · obtain ⟨g, hg⟩ := ht_cnt.exists_eq_range hte
    let V : ℕ → Set S₀ := fun n ↦ U (g n).1
    have hV_cov : (⋃ n, V n) = e.source := by rw [← ht_eq, hg]; ext z; simp [V]
    let D : ℕ → Set S₀ := disjointed V
    have hD_meas : ∀ n, MeasurableSet (D n) :=
      MeasurableSet.disjointed fun n ↦ (hU_open (g n).1).measurableSet
    have hD_disj : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed V
    have hD_cov : (⋃ n, D n) = e.source := (iUnion_disjointed (f := V)).trans hV_cov
    have hA_eq : A = ⋃ n, (A ∩ D n) := by
      rw [← Set.inter_iUnion, hD_cov, Set.inter_eq_left.mpr hA_sub]
    have hAD_disj : Pairwise (Function.onFun Disjoint fun n ↦ A ∩ D n) :=
      fun i j hij ↦ (hD_disj hij).mono Set.inter_subset_right Set.inter_subset_right
    have hAD_img_disj :
        Pairwise (Function.onFun Disjoint fun n ↦ verticalFlow α s '' (A ∩ D n)) := by
      intro i j hij
      change Disjoint _ _
      rw [Set.disjoint_left]
      rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
      have hx₁₂ : x₁ = x₂ := e.injOn (hA_sub hx₁.1) (hA_sub hx₂.1) heq.symm
      exact Set.disjoint_left.mp (hD_disj hij) hx₁.2 (hx₁₂ ▸ hx₂.2)
    have himg_eq : verticalFlow α s '' A = ⋃ n, verticalFlow α s '' (A ∩ D n) := by
      conv_lhs => rw [hA_eq]
      exact Set.image_iUnion
    rw [himg_eq, measure_iUnion hAD_img_disj (fun n ↦
      measurableSet_image_verticalFlow α s (hA.inter (hD_meas n))
        (Set.inter_subset_left.trans hA_sub))]
    conv_rhs => rw [hA_eq]
    rw [measure_iUnion hAD_disj (fun n ↦ hA.inter (hD_meas n))]
    refine tsum_congr fun n ↦ hpiece (g n).1 (A ∩ D n) (hA.inter (hD_meas n))
      (Set.inter_subset_left.trans hA_sub) fun x hx ↦ ?_
    have hxV : x ∈ V n := disjointed_subset V n hx.2
    exact ⟨hxV.1.2, hxV.2⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hte
    have hA_emp : A = ∅ :=
      Set.eq_empty_of_subset (by simpa [hte] using hA_sub.trans ht_eq.symm.subset) rfl
    simp [hA_emp]

/-- Scaling preserves local vertical-flow invariance. -/
theorem isLocalVerticalFlowInvariant_smul [MeasurableSpace S₀]
    {α : TranslationStructure S₀ p₀ κ} {σ : Measure S₀}
    (hσ : IsLocalVerticalFlowInvariant α σ) (c : ℝ≥0∞) :
    IsLocalVerticalFlowInvariant α (c • σ) := fun s A hA hdom ↦ by
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hσ s hA hdom]

/-- Restricting to `(Set.range p₀)ᶜ` preserves local vertical-flow invariance. -/
theorem isLocalVerticalFlowInvariant_restrict_compl_range [MeasurableSpace S₀] [BorelSpace S₀]
    {α : TranslationStructure S₀ p₀ κ} {σ : Measure S₀}
    (hσ : IsLocalVerticalFlowInvariant α σ) :
    IsLocalVerticalFlowInvariant α (σ.restrict (Set.range p₀)ᶜ) := by
  intro s A hA hdom
  have hA_sub : A ⊆ (Set.range p₀)ᶜ := fun x hx ↦ (hdom x hx).1
  have himg_sub : verticalFlow α s '' A ⊆ (Set.range p₀)ᶜ := by
    rintro _ ⟨x, hx, rfl⟩; exact verticalFlow_notMem_range α s (hdom x hx).1
  rw [Measure.restrict_apply (measurableSet_image_verticalFlow α s hA hdom),
    Measure.restrict_apply hA, Set.inter_eq_left.mpr himg_sub, Set.inter_eq_left.mpr hA_sub]
  exact hσ s hA hdom

/-- Pushforward under a marked `C^1` diffeomorphism pulling back `α₂` to `α₁` transports local
vertical-flow invariance. -/
theorem isLocalVerticalFlowInvariant_map_diffeo [MeasurableSpace S₀] [BorelSpace S₀]
    {α₁ α₂ : TranslationStructure S₀ p₀ κ}
    (f : S₀ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₀)
    (hfp : ∀ i : Fin m, f (p₀ i) = p₀ i)
    (hfω : ∀ (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x),
      α₂.realCovector (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) = α₁.realCovector x v)
    {σ : Measure S₀} (hσ : IsLocalVerticalFlowInvariant α₁ σ) :
    IsLocalVerticalFlowInvariant α₂ (σ.map f) := by
  intro s A hA hdom
  have hmeas_img : MeasurableSet (verticalFlow α₂ s '' A) :=
    measurableSet_image_verticalFlow α₂ s hA hdom
  rw [Measure.map_apply f.continuous.measurable hmeas_img,
    Measure.map_apply f.continuous.measurable hA]
  have hdom_pre : ∀ x ∈ f ⁻¹' A, (s, x) ∈ verticalFlowDomain α₁ := fun x hx ↦
    (verticalFlow_diffeo_equivariant f hfp hfω s x).1.mp (hdom (f x) hx)
  have hpre_eq : f ⁻¹' (verticalFlow α₂ s '' A) = verticalFlow α₁ s '' (f ⁻¹' A) := by
    ext x
    constructor
    · rintro ⟨y, hyA, hyx⟩
      refine ⟨f.symm y, by simpa using hyA, ?_⟩
      have h1 := (verticalFlow_diffeo_equivariant f hfp hfω s (f.symm y)).2
      simp only [Diffeomorph.apply_symm_apply] at h1
      exact f.injective (h1.symm.trans hyx)
    · rintro ⟨z, hzA, rfl⟩
      exact ⟨f z, hzA, (verticalFlow_diffeo_equivariant f hfp hfω s z).2⟩
  rw [hpre_eq]
  exact hσ s (hA.preimage f.continuous.measurable) hdom_pre

/-- Diagonal `sl2Geodesic t` deformation preserves local vertical-flow invariance. -/
theorem isLocalVerticalFlowInvariant_linearDeform_diag [MeasurableSpace S₀]
    {α₁ α₂ : TranslationStructure S₀ p₀ κ} {t : ℝ}
    (hdef : α₁.IsLinearlyDeformedBy (sl2Geodesic t).1 α₂)
    {σ : Measure S₀} (hσ : IsLocalVerticalFlowInvariant α₁ σ) :
    IsLocalVerticalFlowInvariant α₂ σ := by
  intro s A hA hdom
  have hdom1 : ∀ x ∈ A, (Real.exp t * s, x) ∈ verticalFlowDomain α₁ := fun x hx ↦
    (verticalFlow_linearDeform_diag hdef s x).1.mp (hdom x hx)
  have himg : verticalFlow α₂ s '' A = verticalFlow α₁ (Real.exp t * s) '' A := by
    ext y; simp only [Set.mem_image]
    exact exists_congr fun x ↦ and_congr_right fun _ ↦ by
      rw [(verticalFlow_linearDeform_diag hdef s x).2]
  rw [himg]
  exact hσ (Real.exp t * s) hA hdom1

end LocalInvariance

/-! ### 3. No vertical saddle connection and total measurable vertical flow -/

section TotalVerticalFlow

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀]
  {m : ℕ} {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- A translation structure has **no vertical saddle connection** if no regular vertical trajectory
terminates in finite time in both forward and backward directions. -/
def NoVerticalSaddleConnection (α : TranslationStructure S₀ p₀ κ) : Prop :=
  ∀ x ∉ Set.range p₀,
    (∀ s ≥ 0, (s, x) ∈ verticalFlowDomain α) ∨ (∀ s ≤ 0, (s, x) ∈ verticalFlowDomain α)

/-- The set of points whose vertical trajectory is defined for all `s : ℝ`. -/
def verticalGoodSet (α : TranslationStructure S₀ p₀ κ) : Set S₀ :=
  {x : S₀ | ∀ s : ℝ, (s, x) ∈ verticalFlowDomain α}

/-- Every point of `verticalGoodSet α` is regular. -/
theorem verticalGoodSet_subset_compl_range (α : TranslationStructure S₀ p₀ κ) :
    verticalGoodSet α ⊆ (Set.range p₀)ᶜ := fun _ hx ↦ (hx 0).1

/-- `verticalGoodSet α` is a countable intersection of open sets, hence Borel measurable. -/
theorem measurableSet_verticalGoodSet [MeasurableSpace S₀] [BorelSpace S₀]
    (α : TranslationStructure S₀ p₀ κ) :
    MeasurableSet (verticalGoodSet α) := by
  have heq : verticalGoodSet α =
      ⋂ n : ℕ, {x : S₀ | ((n : ℝ), x) ∈ verticalFlowDomain α} ∩
        {x : S₀ | (-(n : ℝ), x) ∈ verticalFlowDomain α} := by
    ext x
    simp only [verticalGoodSet, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
    refine ⟨fun hx n ↦ ⟨hx n, hx (-n)⟩, fun hx s ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt |s|
    have hle := abs_lt.mp hn
    exact (ordConnected_verticalFlowDomain_slice α x).out (hx n).2 (hx n).1 ⟨hle.1.le, hle.2.le⟩
  rw [heq]
  refine MeasurableSet.iInter fun n ↦ MeasurableSet.inter ?_ ?_
  · exact ((isOpen_verticalFlowDomain α).preimage
      (continuous_const.prodMk continuous_id)).measurableSet
  · exact ((isOpen_verticalFlowDomain α).preimage
      (continuous_const.prodMk continuous_id)).measurableSet

/-- `verticalGoodSet α` is invariant under `verticalFlow α s`. -/
theorem verticalFlow_mem_verticalGoodSet (α : TranslationStructure S₀ p₀ κ) {x : S₀}
    (hx : x ∈ verticalGoodSet α) (s : ℝ) :
    verticalFlow α s x ∈ verticalGoodSet α := fun t ↦ by
  have h1 : (-s, verticalFlow α s x) ∈ verticalFlowDomain α := neg_mem_verticalFlowDomain α (hx s)
  have h2 : (t + s, verticalFlow α (-s) (verticalFlow α s x)) ∈ verticalFlowDomain α := by
    rw [verticalFlow_neg_verticalFlow α (hx s)]; exact hx (t + s)
  have hadd := (verticalFlow_add α h1 h2).1
  have hsum : -s + (t + s) = t := by ring
  rwa [hsum] at hadd

/-- Total measurable vertical flow on `S₀`: acts by `verticalFlow α s` on `verticalGoodSet α` and
fixes points outside `verticalGoodSet α`. -/
def verticalFlowTotal (α : TranslationStructure S₀ p₀ κ) (s : ℝ) (x : S₀) : S₀ :=
  let _ := Classical.dec (x ∈ verticalGoodSet α)
  if x ∈ verticalGoodSet α then verticalFlow α s x else x

@[simp] theorem verticalFlowTotal_of_mem (α : TranslationStructure S₀ p₀ κ) (s : ℝ) {x : S₀}
    (hx : x ∈ verticalGoodSet α) :
    verticalFlowTotal α s x = verticalFlow α s x := by
  simp only [verticalFlowTotal, ite_eq_left_iff]; intro h; exact (h hx).elim

@[simp] theorem verticalFlowTotal_of_notMem (α : TranslationStructure S₀ p₀ κ) (s : ℝ) {x : S₀}
    (hx : x ∉ verticalGoodSet α) :
    verticalFlowTotal α s x = x := by
  simp only [verticalFlowTotal, ite_eq_right_iff]; intro h; exact (hx h).elim

@[simp] theorem verticalFlowTotal_zero (α : TranslationStructure S₀ p₀ κ) (x : S₀) :
    verticalFlowTotal α 0 x = x := by
  by_cases hx : x ∈ verticalGoodSet α
  · rw [verticalFlowTotal_of_mem α 0 hx, verticalFlow_zero]
  · exact verticalFlowTotal_of_notMem α 0 hx

theorem verticalFlowTotal_add (α : TranslationStructure S₀ p₀ κ) (s t : ℝ) (x : S₀) :
    verticalFlowTotal α (s + t) x = verticalFlowTotal α s (verticalFlowTotal α t x) := by
  by_cases hx : x ∈ verticalGoodSet α
  · have htx : verticalFlow α t x ∈ verticalGoodSet α := verticalFlow_mem_verticalGoodSet α hx t
    rw [verticalFlowTotal_of_mem α (s + t) hx, verticalFlowTotal_of_mem α t hx,
      verticalFlowTotal_of_mem α s htx, (verticalFlow_add α (hx t) (htx s)).2, add_comm]
  · rw [verticalFlowTotal_of_notMem α (s + t) hx, verticalFlowTotal_of_notMem α t hx,
      verticalFlowTotal_of_notMem α s hx]

/-- Joint measurability of `(s, x) ↦ verticalFlowTotal α s x`. -/
theorem measurable_uncurry_verticalFlowTotal [MeasurableSpace S₀] [BorelSpace S₀]
    (α : TranslationStructure S₀ p₀ κ) :
    Measurable (fun p : ℝ × S₀ ↦ verticalFlowTotal α p.1 p.2) := by
  let _ : SecondCountableTopology S₀ := ChartedSpace.secondCountable_of_sigmaCompact ℂ S₀
  let G : Set (ℝ × S₀) := Set.univ ×ˢ verticalGoodSet α
  have hG_meas : MeasurableSet G := MeasurableSet.univ.prod (measurableSet_verticalGoodSet α)
  have hopen := isOpen_verticalFlowDomain α
  have hcont_dom : Continuous (fun p : verticalFlowDomain α ↦ verticalFlow α p.1.1 p.1.2) :=
    (continuousOn_verticalFlow α).domRestrict
  let g : ℝ × S₀ → S₀ := fun p ↦
    let _ := Classical.dec (p ∈ verticalFlowDomain α)
    if p ∈ verticalFlowDomain α then verticalFlow α p.1 p.2 else p.2
  have hg_meas : Measurable g := by
    intro s hs
    have hpre : g ⁻¹' s =
        (Subtype.val '' ((fun p : verticalFlowDomain α ↦ verticalFlow α p.1.1 p.1.2) ⁻¹' s)) ∪
          ((verticalFlowDomain α)ᶜ ∩ Prod.snd ⁻¹' s) := by
      ext p; by_cases hp : p ∈ verticalFlowDomain α <;> simp [g, hp]
    rw [hpre]
    exact ((MeasurableEmbedding.subtype_coe hopen.measurableSet).measurableSet_image.mpr
      (hs.preimage hcont_dom.measurable)).union
      (hopen.measurableSet.compl.inter (hs.preimage measurable_snd))
  intro s hs
  have hpre : (fun p : ℝ × S₀ ↦ verticalFlowTotal α p.1 p.2) ⁻¹' s =
      (G ∩ g ⁻¹' s) ∪ (Gᶜ ∩ Prod.snd ⁻¹' s) := by
    ext p
    by_cases hp : p.2 ∈ verticalGoodSet α
    · have hpG : p ∈ G := ⟨trivial, hp⟩
      have hpD : p ∈ verticalFlowDomain α := hp p.1
      simp [verticalFlowTotal_of_mem α p.1 hp, g, hpG, hpD]
    · have hpG : p ∉ G := fun h ↦ hp h.2
      simp [verticalFlowTotal_of_notMem α p.1 hp, hpG]
  rw [hpre]
  exact (hG_meas.inter (hs.preimage hg_meas)).union
    (hG_meas.compl.inter (hs.preimage measurable_snd))

/-- Coordinate-free full-measure theorem: if `α` has no vertical saddle connection, then every
finite locally vertical-flow-invariant measure giving zero mass to `Set.range p₀` gives full
measure to `verticalGoodSet α`. -/
theorem measure_compl_verticalGoodSet_eq_zero_of_noSaddle [MeasurableSpace S₀] [BorelSpace S₀]
    {α : TranslationStructure S₀ p₀ κ} (hno : NoVerticalSaddleConnection α)
    {σ : Measure S₀} [IsFiniteMeasure σ] (hσ : IsLocalVerticalFlowInvariant α σ)
    (hsing : σ (Set.range p₀) = 0) :
    σ (verticalGoodSet α)ᶜ = 0 := by
  have hbad_dir : ∀ (L : ℝ), L ≠ 0 →
      σ {x : S₀ | x ∉ Set.range p₀ ∧ (L, x) ∉ verticalFlowDomain α} = 0 := by
    intro L hL
    let A : Set S₀ := {x : S₀ | x ∉ Set.range p₀ ∧ (L, x) ∉ verticalFlowDomain α}
    have hA_meas : MeasurableSet A :=
      (Set.finite_range p₀).isClosed.isOpen_compl.measurableSet.inter
        ((isOpen_verticalFlowDomain α).preimage
          (continuous_const.prodMk continuous_id)).measurableSet.compl
    have hA_opp : ∀ x ∈ A, ∀ c : ℝ, 0 ≤ c → (-(c * L), x) ∈ verticalFlowDomain α := by
      intro x hx c hc
      rcases lt_or_gt_of_ne hL with hLneg | hLpos
      · rcases hno x hx.1 with hfwd | hbwd
        · exact hfwd (-(c * L)) (by nlinarith)
        · exact (hx.2 (hbwd L hLneg.le)).elim
      · rcases hno x hx.1 with hfwd | hbwd
        · exact (hx.2 (hfwd L hLpos.le)).elim
        · exact hbwd (-(c * L)) (by nlinarith)
    let S : ℕ → Set S₀ := fun k ↦ verticalFlow α (-((k : ℝ) * L)) '' A
    have hS_meas : ∀ k, MeasurableSet (S k) := fun k ↦
      measurableSet_image_verticalFlow α (-((k : ℝ) * L)) hA_meas
        fun x hx ↦ hA_opp x hx k (Nat.cast_nonneg k)
    have hS_eq : ∀ k, σ (S k) = σ A := fun k ↦
      hσ (-((k : ℝ) * L)) hA_meas fun x hx ↦ hA_opp x hx k (Nat.cast_nonneg k)
    have hS_disj : Pairwise (Function.onFun Disjoint S) := by
      intro j k hjk
      wlog hlt : j < k generalizing j k
      · exact (this hjk.symm (lt_of_le_of_ne (not_lt.mp hlt) hjk.symm)).symm
      change Disjoint _ _
      rw [Set.disjoint_left]
      rintro y ⟨x₁, hx₁A, rfl⟩ ⟨x₂, hx₂A, heq⟩
      have hdom1 := hA_opp x₁ hx₁A j (Nat.cast_nonneg j)
      have hdom2 := hA_opp x₂ hx₂A k (Nat.cast_nonneg k)
      have hdom2_neg : ((k : ℝ) * L, verticalFlow α (-((k : ℝ) * L)) x₂) ∈
          verticalFlowDomain α := by
        simpa only [neg_neg] using neg_mem_verticalFlowDomain α hdom2
      have hdiff_dom : (((k : ℝ) - (j : ℝ)) * L, x₁) ∈ verticalFlowDomain α := by
        have hstep := (verticalFlow_add α hdom1 (heq ▸ hdom2_neg)).1
        have hsum : -((j : ℝ) * L) + (k : ℝ) * L = ((k : ℝ) - (j : ℝ)) * L := by ring
        rwa [hsum] at hstep
      have hkj : (1 : ℝ) ≤ (k : ℝ) - (j : ℝ) := by
        have hk : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        linarith
      rcases lt_or_gt_of_ne hL with hLneg | hLpos
      · exact hx₁A.2 ((ordConnected_verticalFlowDomain_slice α x₁).out hdiff_dom
          (zero_mem_verticalFlowDomain α hx₁A.1) ⟨by nlinarith, hLneg.le⟩)
      · exact hx₁A.2 ((ordConnected_verticalFlowDomain_slice α x₁).out
          (zero_mem_verticalFlowDomain α hx₁A.1) hdiff_dom ⟨hLpos.le, by nlinarith⟩)
    have hsum_le : (∑' k : ℕ, σ (S k)) ≤ σ Set.univ := by
      rw [← measure_iUnion hS_disj hS_meas]; exact measure_mono (Set.subset_univ _)
    simp only [hS_eq] at hsum_le
    by_contra hne
    rw [ENNReal.tsum_const_eq_top_of_ne_zero hne] at hsum_le
    exact (measure_lt_top σ Set.univ).not_ge hsum_le
  have hsub : (verticalGoodSet α)ᶜ ⊆ Set.range p₀ ∪
      (⋃ n : ℕ, {x : S₀ | x ∉ Set.range p₀ ∧ (((n + 1 : ℕ) : ℝ), x) ∉ verticalFlowDomain α}) ∪
      (⋃ n : ℕ, {x : S₀ | x ∉ Set.range p₀ ∧ (-((n + 1 : ℕ) : ℝ), x) ∉ verticalFlowDomain α}) := by
    intro x hx
    by_cases hxr : x ∈ Set.range p₀
    · exact Or.inl (Or.inl hxr)
    · simp only [verticalGoodSet, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hx
      obtain ⟨s, hs⟩ := hx
      obtain ⟨n, hn⟩ := exists_nat_gt |s|
      have h0 := zero_mem_verticalFlowDomain α hxr
      by_cases hs_nn : 0 ≤ s
      · refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨n, hxr, fun hdom ↦ hs ?_⟩))
        have hle : s ≤ ((n + 1 : ℕ) : ℝ) := by have := abs_lt.mp hn; push_cast; linarith
        exact (ordConnected_verticalFlowDomain_slice α x).out h0 hdom ⟨hs_nn, hle⟩
      · push Not at hs_nn
        refine Or.inr (Set.mem_iUnion.mpr ⟨n, hxr, fun hdom ↦ hs ?_⟩)
        have hle : -((n + 1 : ℕ) : ℝ) ≤ s := by have := abs_lt.mp hn; push_cast; linarith
        exact (ordConnected_verticalFlowDomain_slice α x).out hdom h0 ⟨hle, hs_nn.le⟩
  refine measure_mono_null hsub (measure_union_null (measure_union_null hsing ?_) ?_)
  · exact measure_iUnion_null fun n ↦ hbad_dir ((n + 1 : ℕ) : ℝ) (by positivity)
  · exact measure_iUnion_null fun n ↦
      hbad_dir (-((n + 1 : ℕ) : ℝ)) (neg_ne_zero.mpr (by positivity))

/-- Any locally vertical-flow-invariant measure giving full measure to `verticalGoodSet α` is
preserved by `verticalFlowTotal α s` for every `s : ℝ`. -/
theorem measurePreserving_verticalFlowTotal_of_localFlowInvariant [MeasurableSpace S₀]
    [BorelSpace S₀] {α : TranslationStructure S₀ p₀ κ} {σ : Measure S₀}
    (hσ : IsLocalVerticalFlowInvariant α σ) (hfull : σ (verticalGoodSet α)ᶜ = 0) (s : ℝ) :
    MeasurePreserving (verticalFlowTotal α s) σ σ := by
  have hmeas : Measurable (verticalFlowTotal α s) :=
    (measurable_uncurry_verticalFlowTotal α).comp (measurable_const.prodMk measurable_id)
  refine ⟨hmeas, ?_⟩
  ext A hA
  rw [Measure.map_apply hmeas hA]
  have hG : MeasurableSet (verticalGoodSet α) := measurableSet_verticalGoodSet α
  have hpre_eq : verticalFlowTotal α s ⁻¹' A ∩ verticalGoodSet α =
      verticalFlow α (-s) '' (A ∩ verticalGoodSet α) := by
    ext x
    constructor
    · rintro ⟨hxA, hxG⟩
      refine ⟨verticalFlow α s x, ⟨?_, verticalFlow_mem_verticalGoodSet α hxG s⟩,
        verticalFlow_neg_verticalFlow α (hxG s)⟩
      simpa only [Set.mem_preimage, verticalFlowTotal_of_mem α s hxG] using hxA
    · rintro ⟨y, ⟨hyA, hyG⟩, rfl⟩
      have hxG : verticalFlow α (-s) y ∈ verticalGoodSet α :=
        verticalFlow_mem_verticalGoodSet α hyG (-s)
      refine ⟨?_, hxG⟩
      have h1 : verticalFlow α s (verticalFlow α (-s) y) = y := by
        have := verticalFlow_neg_verticalFlow α (hyG (-s))
        rwa [neg_neg] at this
      simpa only [Set.mem_preimage, verticalFlowTotal_of_mem α s hxG, h1] using hyA
  have h_inter : ∀ E : Set S₀, σ E = σ (E ∩ verticalGoodSet α) := fun E ↦ by
    rw [← measure_inter_add_sdiff E hG,
      measure_mono_null (Set.sdiff_subset_compl E (verticalGoodSet α)) hfull, add_zero]
  rw [h_inter (verticalFlowTotal α s ⁻¹' A), h_inter A, hpre_eq]
  exact hσ (-s) (hA.inter hG) fun y hy ↦ hy.2 (-s)

end TotalVerticalFlow

end Dynamics
