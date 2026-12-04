module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import PaperLib.Analysis.LocallyConvex.CompactStateSpace

import Mathlib.Data.Finsupp.Encodable
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.ContinuousMap.Lattice
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.UniformSpace.UniformEmbedding
import PaperLib.GroupTheory.Amenable.FixedPoint
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic

/-!
# Cocycle-Induced Actions and Radon--Nikodym State-Space Disintegration

This module develops general measure-theoretic and functional-analytic tools for cocycle-twisted
skew-product actions and disintegration into weak-$*$ states:

1. **Cocycle-Induced Actions**: Given a left `G`-action on `Ω`, a left `Q`-action on `W`, and a
   1-cocycle `c : G → Ω → Q` satisfying `c 1 x = 1` and `c (g₁ * g₂) x = c g₁ (g₂ • x) * c g₂ x`,
   `PaperLib.MeasureTheory.cocycleInducedSMul c` defines a left `G`-action on `Ω × W`. When `Ω`,
   `G`, `Q`, and `W` carry compatible topologies and `c` is continuous into discrete `Q`, the
   induced action is jointly continuous and converts `H`-invariant states on `C(Ω × Z, ℝ)`
   projecting to `m` into regular `H`-invariant Borel probability measures on `Ω × Z`.
2. **Radon--Nikodym Disintegration into `StateSpace Z`**: For any measurable space `(Ω, m)` and
   compact Hausdorff second-countable space `Z`, any Borel probability measure `μ'` on `Ω × Z`
   with first marginal `m` admits a Borel measurable disintegration `φ : Ω → StateSpace Z`
   satisfying `∫ x in A, (φ x).1 f ∂m = ∫ p in Prod.fst ⁻¹' A, f p.2 ∂μ'` for all `f : C(Z, ℝ)`
   and measurable `A ⊆ Ω`.
3. **Cocycle Equivariance**: Whenever `g : G` preserves `m` on `Ω` and preserves `μ'` under
   `cocycleInducedSMul c g`, the disintegration `φ` satisfies `φ (g • x) = c g x • φ x` for
   `m`-almost every `x : Ω`.

## Main declarations

- `PaperLib.MeasureTheory.cocycleInducedSMul`,
  `PaperLib.MeasureTheory.cocycleInducedSMul_fst`,
  `PaperLib.MeasureTheory.cocycleInducedSMul_snd`,
  `PaperLib.MeasureTheory.cocycleInducedSMul_one`,
  `PaperLib.MeasureTheory.cocycleInducedSMul_mul`,
  `PaperLib.MeasureTheory.cocycleInducedMulAction`,
  `PaperLib.MeasureTheory.continuous_cocycleInducedSMul`,
  `PaperLib.MeasureTheory.continuous_cocycleInducedSMul_const`,
  `PaperLib.MeasureTheory.cocycleInducedHomeomorph`,
  `PaperLib.MeasureTheory.exists_measure_of_cocycleInvariantState`:
  cocycle-twisted skew-product actions and invariant Borel probability measures from states.
- `PaperLib.MeasureTheory.exists_state_disintegration`,
  `PaperLib.MeasureTheory.state_disintegration_equivariant`:
  Radon--Nikodym state-space disintegration and almost-everywhere cocycle equivariance.
-/

open Filter MeasureTheory PaperLib.Analysis Set Topology
open scoped ENNReal NNReal Pointwise

namespace PaperLib.MeasureTheory

/-! ### 1. Cocycle-Induced Actions and Invariant Measures from States -/

section CocycleAction

/-- Induced left action of `G` on `Ω × W` twisted by a cocycle `c : G → Ω → Q`. -/
@[expose] public def cocycleInducedSMul {G Ω Q W : Type*} [SMul G Ω] [SMul Q W]
    (c : G → Ω → Q) (g : G) (p : Ω × W) : Ω × W :=
  (g • p.1, c g p.1 • p.2)

/-- First coordinate of `cocycleInducedSMul`. -/
@[simp] public lemma cocycleInducedSMul_fst {G Ω Q W : Type*} [SMul G Ω] [SMul Q W]
    (c : G → Ω → Q) (g : G) (p : Ω × W) :
    (cocycleInducedSMul c g p).1 = g • p.1 := by rfl

/-- Second coordinate of `cocycleInducedSMul`. -/
@[simp] public lemma cocycleInducedSMul_snd {G Ω Q W : Type*} [SMul G Ω] [SMul Q W]
    (c : G → Ω → Q) (g : G) (p : Ω × W) :
    (cocycleInducedSMul c g p).2 = c g p.1 • p.2 := by rfl

/-- Identity law for `cocycleInducedSMul` from `c 1 x = 1`. -/
public lemma cocycleInducedSMul_one {G Ω Q W : Type*} [Monoid G] [MulAction G Ω]
    [Monoid Q] [MulAction Q W] (c : G → Ω → Q) (hc_one : ∀ x : Ω, c 1 x = 1) (p : Ω × W) :
    cocycleInducedSMul c 1 p = p := by
  ext <;> simp [cocycleInducedSMul, hc_one]

/-- Multiplicativity of `cocycleInducedSMul` from the 1-cocycle identity
`c (g₁ * g₂) x = c g₁ (g₂ • x) * c g₂ x`. -/
public lemma cocycleInducedSMul_mul {G Ω Q W : Type*} [Monoid G] [MulAction G Ω]
    [Monoid Q] [MulAction Q W] (c : G → Ω → Q)
    (hc_mul : ∀ g₁ g₂ : G, ∀ x : Ω, c (g₁ * g₂) x = c g₁ (g₂ • x) * c g₂ x)
    (g₁ g₂ : G) (p : Ω × W) :
    cocycleInducedSMul c (g₁ * g₂) p =
      cocycleInducedSMul c g₁ (cocycleInducedSMul c g₂ p) := by
  ext
  · simp [cocycleInducedSMul, mul_smul]
  · simp [cocycleInducedSMul, hc_mul, mul_smul]

/-- `MulAction` structure for `cocycleInducedSMul c` on `Ω × W`. -/
@[expose, instance_reducible]
public def cocycleInducedMulAction {G Ω Q : Type*} (W : Type*) [Monoid G] [MulAction G Ω]
    [Monoid Q] [MulAction Q W] (c : G → Ω → Q) (hc_one : ∀ x : Ω, c 1 x = 1)
    (hc_mul : ∀ g₁ g₂ : G, ∀ x : Ω, c (g₁ * g₂) x = c g₁ (g₂ • x) * c g₂ x) :
    MulAction G (Ω × W) where
  smul := cocycleInducedSMul c
  one_smul := cocycleInducedSMul_one c hc_one
  mul_smul := cocycleInducedSMul_mul c hc_mul

/-- Joint continuity of `cocycleInducedSMul c` when `G` acts continuously on `Ω` and
`c : G × Ω → Q` is continuous into a discrete space `Q`. -/
public lemma continuous_cocycleInducedSMul {G Ω Q W : Type*}
    [TopologicalSpace G] [TopologicalSpace Ω] [SMul G Ω] [ContinuousSMul G Ω]
    [TopologicalSpace Q] [DiscreteTopology Q]
    [TopologicalSpace W] [SMul Q W] [ContinuousConstSMul Q W]
    (c : G → Ω → Q) (hc_cont : Continuous (fun p : G × Ω ↦ c p.1 p.2)) :
    Continuous (fun p : G × (Ω × W) ↦ cocycleInducedSMul c p.1 p.2) := by
  refine Continuous.prodMk ?_ ?_
  · exact continuous_smul.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  · rw [continuous_iff_continuousAt]
    rintro ⟨g₀, x₀, w₀⟩
    let q₀ : Q := c g₀ x₀
    have hev : ∀ᶠ q in 𝓝 (g₀, x₀), c q.1 q.2 = q₀ :=
      (hc_cont.isOpen_preimage {q₀} (isOpen_discrete _)).mem_nhds rfl
    have hcont_rhs : ContinuousAt
        (fun p : G × (Ω × W) ↦ q₀ • p.2.2) (g₀, x₀, w₀) :=
      ((continuous_const_smul q₀).comp (continuous_snd.comp continuous_snd)).continuousAt
    refine hcont_rhs.congr ?_
    have hproj_cont : Continuous (fun p : G × (Ω × W) ↦ (p.1, p.2.1)) :=
      continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    filter_upwards [hproj_cont.continuousAt.preimage_mem_nhds hev] with p hp
    change q₀ • p.2.2 = (cocycleInducedSMul c p.1 p.2).2
    rw [cocycleInducedSMul_snd, hp]

/-- Continuity of `cocycleInducedSMul c g` for a fixed `g : G`. -/
public lemma continuous_cocycleInducedSMul_const {G Ω Q W : Type*}
    [TopologicalSpace Ω] [SMul G Ω] [ContinuousConstSMul G Ω]
    [TopologicalSpace Q] [DiscreteTopology Q]
    [TopologicalSpace W] [SMul Q W] [ContinuousConstSMul Q W]
    (c : G → Ω → Q) (g : G) (hc_cont : Continuous (c g)) :
    Continuous (cocycleInducedSMul c g : Ω × W → Ω × W) := by
  refine Continuous.prodMk ((continuous_const_smul g).comp continuous_fst) ?_
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, w₀⟩
  let q₀ : Q := c g x₀
  have hev : ∀ᶠ x in 𝓝 x₀, c g x = q₀ :=
    (hc_cont.isOpen_preimage {q₀} (isOpen_discrete _)).mem_nhds rfl
  have hcont_rhs : ContinuousAt (fun p : Ω × W ↦ q₀ • p.2) (x₀, w₀) :=
    ((continuous_const_smul q₀).comp continuous_snd).continuousAt
  refine hcont_rhs.congr ?_
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hev] with p hp
  change q₀ • p.2 = (cocycleInducedSMul c g p).2
  rw [cocycleInducedSMul_snd, hp]

/-- Homeomorphism of `Ω × W` given by `cocycleInducedSMul c g`. -/
public def cocycleInducedHomeomorph {G Ω Q W : Type*} [Group G] [MulAction G Ω]
    [TopologicalSpace Ω] [ContinuousConstSMul G Ω]
    [Group Q] [MulAction Q W] [TopologicalSpace Q] [DiscreteTopology Q]
    [TopologicalSpace W] [ContinuousConstSMul Q W]
    (c : G → Ω → Q) (hc_one : ∀ x : Ω, c 1 x = 1)
    (hc_mul : ∀ g₁ g₂ : G, ∀ x : Ω, c (g₁ * g₂) x = c g₁ (g₂ • x) * c g₂ x)
    (hc_cont : ∀ g : G, Continuous (c g)) (g : G) :
    (Ω × W) ≃ₜ (Ω × W) where
  toFun := cocycleInducedSMul c g
  invFun := cocycleInducedSMul c g⁻¹
  left_inv p := by
    rw [← cocycleInducedSMul_mul c hc_mul, inv_mul_cancel, cocycleInducedSMul_one c hc_one]
  right_inv p := by
    rw [← cocycleInducedSMul_mul c hc_mul, mul_inv_cancel, cocycleInducedSMul_one c hc_one]
  continuous_toFun := continuous_cocycleInducedSMul_const c g (hc_cont g)
  continuous_invFun := continuous_cocycleInducedSMul_const c g⁻¹ (hc_cont g⁻¹)

/-- Convert an `H`-invariant state on `C(Ω × Z, ℝ)` projecting to `m` into a regular
`H`-invariant Borel probability measure on `Ω × Z` projecting to `m`. -/
public theorem exists_measure_of_cocycleInvariantState
    {G Ω Q Z : Type*} [Group G] [MulAction G Ω]
    [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω] [SecondCountableTopology Ω]
    [MeasurableSpace Ω] [BorelSpace Ω]
    [ContinuousConstSMul G Ω] (m : Measure Ω) [IsFiniteMeasure m]
    [Group Q] [TopologicalSpace Q] [DiscreteTopology Q]
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [BorelSpace Z] [MulAction Q Z] [ContinuousConstSMul Q Z]
    (c : G → Ω → Q) (hc_one : ∀ x : Ω, c 1 x = 1)
    (hc_mul : ∀ g₁ g₂ : G, ∀ x : Ω, c (g₁ * g₂) x = c g₁ (g₂ • x) * c g₂ x)
    (hc_cont : ∀ g : G, Continuous (c g))
    {H : Subgroup G} (L : StateSpace (Ω × Z))
    (hmarg : ∀ h : C(Ω, ℝ), L.1 (h.comp ⟨Prod.fst, continuous_fst⟩) = ∫ x, h x ∂m)
    (hinv : ∀ g ∈ H, ∀ F : C(Ω × Z, ℝ),
      L.1 (F.comp ⟨cocycleInducedSMul c g, continuous_cocycleInducedSMul_const c g (hc_cont g)⟩) =
        L.1 F) :
    ∃ μ' : Measure (Ω × Z), IsProbabilityMeasure μ' ∧ μ'.Regular ∧
      μ'.map Prod.fst = m ∧
      (∀ F : C(Ω × Z, ℝ), ∫ p, F p ∂μ' = L.1 F) ∧
      ∀ g ∈ H, μ'.map (cocycleInducedSMul c g) = μ' := by
  let actH : MulAction H (Ω × Z) :=
    { smul g p := cocycleInducedSMul c g.1 p
      one_smul p := cocycleInducedSMul_one c hc_one p
      mul_smul g₁ g₂ p := cocycleInducedSMul_mul c hc_mul g₁.1 g₂.1 p }
  have hcc : @ContinuousConstSMul H (Ω × Z) _ actH.toSMul :=
    ⟨fun g ↦ continuous_cocycleInducedSMul_const c g.1 (hc_cont g.1)⟩
  have hstate : @ContinuousMap.IsInvariantState (Ω × Z) _ H actH.toSMul hcc
      (stateToPositiveLinearMap L) := by
    refine (@ContinuousMap.isInvariantState_iff (Ω × Z) _ H actH.toSMul hcc
      (stateToPositiveLinearMap L)).mpr
        ⟨by simp [stateToPositiveLinearMap_apply], fun g F ↦ ?_⟩
    rw [stateToPositiveLinearMap_apply, stateToPositiveLinearMap_apply]
    have hcomp : F.comp ⟨@HSMul.hSMul H (Ω × Z) (Ω × Z) (@instHSMul H (Ω × Z) actH.toSMul) g,
        @continuous_const_smul H (Ω × Z) _ actH.toSMul hcc g⟩ =
        F.comp ⟨cocycleInducedSMul c g.1,
          continuous_cocycleInducedSMul_const c g.1 (hc_cont g.1)⟩ :=
      by ext p; rfl
    rw [hcomp]
    exact hinv g.1 g.2 F
  obtain ⟨μ', hprob, hreg, hsmul, hint, -⟩ :=
    @TauCeti.exists_isProbabilityMeasure_regular_of_isInvariantState H (Ω × Z)
      _ _ _ _ _ _ actH hcc (stateToPositiveLinearMap L) hstate
  have hmap_fst : μ'.map Prod.fst = m := by
    have _ : IsFiniteMeasure (μ'.map Prod.fst) := Measure.isFiniteMeasure_map μ' Prod.fst
    refine Measure.ext_of_integral_eq_on_compactlySupported fun h ↦ ?_
    change ∫ x, h.toContinuousMap x ∂(μ'.map Prod.fst) = ∫ x, h.toContinuousMap x ∂m
    rw [MeasureTheory.integral_map continuous_fst.aemeasurable
      h.toContinuousMap.continuous.aestronglyMeasurable]
    exact ((hint (h.toContinuousMap.comp ⟨Prod.fst, continuous_fst⟩)).trans
      (stateToPositiveLinearMap_apply L _)).trans (hmarg h.toContinuousMap)
  have hmap_H : ∀ g ∈ H, μ'.map (cocycleInducedSMul c g) = μ' := fun g hg ↦ by
    ext A hA
    rw [Measure.map_apply (continuous_cocycleInducedSMul_const c g (hc_cont g)).measurable hA]
    exact @MeasureTheory.measure_preimage_smul H (Ω × Z) _ _ actH μ' hsmul ⟨g, hg⟩ A
  exact ⟨μ', hprob, hreg, hmap_fst,
    fun F ↦ (hint F).trans (stateToPositiveLinearMap_apply L F), hmap_H⟩

end CocycleAction

/-! ### 2. Radon--Nikodym Disintegration and Cocycle Equivariance -/

section Disintegration

private lemma integrable_comp_snd {Ω Z : Type*} [MeasurableSpace Ω]
    [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    (μ' : Measure (Ω × Z)) [IsFiniteMeasure μ'] (f : C(Z, ℝ)) :
    Integrable (fun p : Ω × Z ↦ f p.2) μ' :=
  Integrable.of_bound (f.continuous.measurable.comp measurable_snd).aestronglyMeasurable ‖f‖
    (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs]
      exact ContinuousMap.norm_coe_le_norm f p.2)

/-- Existence of a Borel measurable disintegration `φ : Ω → StateSpace Z` for any Borel
probability measure `μ'` on `Ω × Z` projecting to `m : Measure Ω`. -/
public theorem exists_state_disintegration
    {Ω Z : Type*} [MeasurableSpace Ω] (m : Measure Ω)
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [Nonempty Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ' : Measure (Ω × Z)) [IsProbabilityMeasure μ']
    (hmarg : μ'.map Prod.fst = m) :
    ∃ φ : Ω → StateSpace Z, Measurable φ ∧
      ∀ (f : C(Z, ℝ)) (A : Set Ω), MeasurableSet A →
        ∫ x in A, (φ x).1 f ∂m = ∫ p in Prod.fst ⁻¹' A, f p.2 ∂μ' := by
  classical
  have hm_prob : IsProbabilityMeasure m :=
    ⟨by rw [← hmarg, Measure.map_apply measurable_fst .univ, Set.preimage_univ, measure_univ]⟩
  -- Countable dense `ℚ`-subspace `D₀ ⊆ C(Z, ℝ)` containing `1`
  obtain ⟨S₀, hS₀_count, hS₀_dense⟩ := TopologicalSpace.exists_countable_dense C(Z, ℝ)
  let S₁ : Set C(Z, ℝ) := insert (1 : C(Z, ℝ)) S₀
  have _ : Countable S₁ := (hS₀_count.insert 1).to_subtype
  let D₀ : Submodule ℚ C(Z, ℝ) := Submodule.span ℚ S₁
  have hD₀_dense : Dense (D₀ : Set C(Z, ℝ)) :=
    hS₀_dense.mono (fun f hf ↦ Submodule.subset_span (Set.mem_insert_of_mem 1 hf))
  have h1_mem_D₀ : (1 : C(Z, ℝ)) ∈ D₀ := Submodule.subset_span (Set.mem_insert 1 S₀)
  have _ : Countable D₀ := by
    let lin : (S₁ →₀ ℚ) → D₀ := fun c ↦
      ⟨Finsupp.linearCombination ℚ (Subtype.val : S₁ → C(Z, ℝ)) c, by
        rw [Finsupp.linearCombination_apply]
        exact Submodule.sum_mem D₀ fun s _ ↦
          Submodule.smul_mem D₀ _ (Submodule.subset_span s.2)⟩
    have hsurj : Function.Surjective lin := fun ⟨f, hf⟩ ↦ by
      rw [Submodule.mem_span_set'] at hf
      obtain ⟨n, q, g, hsum⟩ := hf
      refine ⟨∑ i : Fin n, Finsupp.single (g i) (q i), Subtype.ext ?_⟩
      simp [lin, map_sum, Finsupp.linearCombination_single, hsum]
    exact Function.Surjective.countable hsurj
  -- Nonnegative Radon--Nikodym densities `ρPos` and signed densities `ρRaw`
  let lamPos : C(Z, ℝ) → Measure Ω := fun f ↦
    (μ'.withDensity (fun p ↦ ENNReal.ofReal (f p.2))).map Prod.fst
  have hlamPos_le : ∀ f : C(Z, ℝ), lamPos f ≤ ENNReal.ofReal ‖f‖ • m := fun f ↦ by
    refine Measure.le_iff.mpr fun A hA ↦ ?_
    rw [Measure.map_apply measurable_fst hA,
      withDensity_apply _ (measurable_fst hA), smul_apply, smul_eq_mul,
      ← hmarg, Measure.map_apply measurable_fst hA]
    calc ∫⁻ p in Prod.fst ⁻¹' A, ENNReal.ofReal (f p.2) ∂μ'
        ≤ ∫⁻ _ in Prod.fst ⁻¹' A, ENNReal.ofReal ‖f‖ ∂μ' :=
          setLIntegral_mono' (measurable_fst hA) fun p _ ↦
            ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (ContinuousMap.norm_coe_le_norm f p.2))
      _ = ENNReal.ofReal ‖f‖ * μ' (Prod.fst ⁻¹' A) := by simp
  have hlamPos_fin : ∀ f : C(Z, ℝ), IsFiniteMeasure (lamPos f) := fun f ↦
    ⟨lt_of_le_of_lt (hlamPos_le f Set.univ) (by simp)⟩
  have hlamPos_ac : ∀ f : C(Z, ℝ), lamPos f ≪ m := fun f ↦
    (Measure.absolutelyContinuous_of_le (hlamPos_le f)).trans
      (Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _)
  let ρPos : C(Z, ℝ) → Ω → ℝ := fun f x ↦ ((lamPos f).rnDeriv m x).toReal
  have hρPos_meas : ∀ f : C(Z, ℝ), Measurable (ρPos f) := fun f ↦
    (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hρPos_int : ∀ f : C(Z, ℝ), Integrable (ρPos f) m := fun f ↦ by
    have _ := hlamPos_fin f
    exact integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top _ Set.univ))
  have hρPos_setInt : ∀ (f : C(Z, ℝ)), 0 ≤ f → ∀ (A : Set Ω), MeasurableSet A →
      ∫ x in A, ρPos f x ∂m = ∫ p in Prod.fst ⁻¹' A, f p.2 ∂μ' := fun f hf A hA ↦ by
    have _ := hlamPos_fin f
    rw [Measure.setIntegral_toReal_rnDeriv (hlamPos_ac f) A, Measure.real_def,
      Measure.map_apply measurable_fst hA, withDensity_apply _ (measurable_fst hA)]
    exact (integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun p : Ω × Z ↦ (hf p.2 : (0 : ℝ) ≤ f p.2))
      (f.continuous.measurable.comp measurable_snd).aestronglyMeasurable).symm
  let fPos : C(Z, ℝ) → C(Z, ℝ) := fun f ↦ f ⊔ 0
  let fNeg : C(Z, ℝ) → C(Z, ℝ) := fun f ↦ (-f) ⊔ 0
  let ρRaw : C(Z, ℝ) → Ω → ℝ := fun f x ↦ ρPos (fPos f) x - ρPos (fNeg f) x
  have hρRaw_meas : ∀ f : C(Z, ℝ), Measurable (ρRaw f) := fun f ↦
    (hρPos_meas (fPos f)).sub (hρPos_meas (fNeg f))
  have hρRaw_int : ∀ f : C(Z, ℝ), Integrable (ρRaw f) m := fun f ↦
    (hρPos_int (fPos f)).sub (hρPos_int (fNeg f))
  have hρRaw_setInt : ∀ (f : C(Z, ℝ)) (A : Set Ω), MeasurableSet A →
      ∫ x in A, ρRaw f x ∂m = ∫ p in Prod.fst ⁻¹' A, f p.2 ∂μ' := fun f A hA ↦ by
    have hp0 : 0 ≤ fPos f := le_sup_right
    have hn0 : 0 ≤ fNeg f := le_sup_right
    have hi_p : IntegrableOn (fun p : Ω × Z ↦ (fPos f) p.2) (Prod.fst ⁻¹' A) μ' :=
      (integrable_comp_snd μ' (fPos f)).integrableOn
    have hi_n : IntegrableOn (fun p : Ω × Z ↦ (fNeg f) p.2) (Prod.fst ⁻¹' A) μ' :=
      (integrable_comp_snd μ' (fNeg f)).integrableOn
    calc ∫ x in A, ρRaw f x ∂m
        = ∫ x in A, ρPos (fPos f) x ∂m - ∫ x in A, ρPos (fNeg f) x ∂m :=
          integral_sub (hρPos_int (fPos f)).integrableOn (hρPos_int (fNeg f)).integrableOn
      _ = ∫ p in Prod.fst ⁻¹' A, (fPos f) p.2 ∂μ' -
            ∫ p in Prod.fst ⁻¹' A, (fNeg f) p.2 ∂μ' := by
          rw [hρPos_setInt (fPos f) hp0 A hA, hρPos_setInt (fNeg f) hn0 A hA]
      _ = ∫ p in Prod.fst ⁻¹' A, ((fPos f) p.2 - (fNeg f) p.2) ∂μ' :=
          (integral_sub hi_p hi_n).symm
      _ = ∫ p in Prod.fst ⁻¹' A, f p.2 ∂μ' := by
          refine setIntegral_congr_fun (measurable_fst hA) fun p _ ↦ ?_
          change max (f p.2) 0 - max (-f p.2) 0 = f p.2
          rcases le_total 0 (f p.2) with h | h
          · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
          · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
  -- Almost-everywhere linearity, normalization, and norm bound
  have hae_add : ∀ f g : C(Z, ℝ),
      ρRaw (f + g) =ᵐ[m] fun x ↦ ρRaw f x + ρRaw g x := fun f g ↦ by
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun _ _ _ ↦ (hρRaw_int _).integrableOn)
      (fun _ _ _ ↦ ((hρRaw_int f).add (hρRaw_int g)).integrableOn)
      fun A hA _ ↦ ?_
    have hi_f : IntegrableOn (fun p : Ω × Z ↦ f p.2) (Prod.fst ⁻¹' A) μ' :=
      (integrable_comp_snd μ' f).integrableOn
    have hi_g : IntegrableOn (fun p : Ω × Z ↦ g p.2) (Prod.fst ⁻¹' A) μ' :=
      (integrable_comp_snd μ' g).integrableOn
    rw [hρRaw_setInt (f + g) A hA,
      integral_add (hρRaw_int f).integrableOn (hρRaw_int g).integrableOn,
      hρRaw_setInt f A hA, hρRaw_setInt g A hA, ← integral_add hi_f hi_g]
    rfl
  have hae_smul : ∀ (q : ℚ) (f : C(Z, ℝ)),
      ρRaw ((q : ℝ) • f) =ᵐ[m] fun x ↦ (q : ℝ) * ρRaw f x := fun q f ↦ by
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun _ _ _ ↦ (hρRaw_int _).integrableOn)
      (fun _ _ _ ↦ ((hρRaw_int f).const_mul (q : ℝ)).integrableOn)
      fun A hA _ ↦ ?_
    rw [hρRaw_setInt ((q : ℝ) • f) A hA, integral_const_mul, hρRaw_setInt f A hA,
      ← integral_const_mul]
    rfl
  have hae_one : ρRaw 1 =ᵐ[m] fun _ ↦ (1 : ℝ) := by
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun _ _ _ ↦ (hρRaw_int 1).integrableOn)
      (fun _ _ _ ↦ (integrable_const (1 : ℝ)).integrableOn)
      fun A hA _ ↦ ?_
    rw [hρRaw_setInt 1 A hA]
    simp only [ContinuousMap.one_apply, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
    rw [← hmarg, Measure.map_apply measurable_fst hA]
  have hae_bound : ∀ f : C(Z, ℝ), ∀ᵐ x ∂m, |ρRaw f x| ≤ ‖f‖ := fun f ↦ by
    have hle : ∀ᵐ x ∂m, 0 ≤ ‖f‖ - ρRaw f x := by
      refine ae_nonneg_of_forall_setIntegral_nonneg ((integrable_const ‖f‖).sub (hρRaw_int f))
        fun A hA _ ↦ ?_
      rw [integral_sub (integrable_const ‖f‖).integrableOn (hρRaw_int f).integrableOn,
        hρRaw_setInt f A hA, setIntegral_const, smul_eq_mul]
      have h1 :
          ∫ p in Prod.fst ⁻¹' A, f p.2 ∂μ' ≤ ∫ _ in Prod.fst ⁻¹' A, ‖f‖ ∂μ' :=
        setIntegral_mono_on (integrable_comp_snd μ' f).integrableOn
          (integrable_const ‖f‖).integrableOn (measurable_fst hA)
          fun p _ ↦ (le_abs_self _).trans (ContinuousMap.norm_coe_le_norm f p.2)
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, ← Measure.map_apply
        measurable_fst hA, hmarg] at h1
      change 0 ≤ m.real A * ‖f‖ - ∫ p in Prod.fst ⁻¹' A, f p.2 ∂μ'
      rw [Measure.real_def]
      linarith
    have hge : ∀ᵐ x ∂m, 0 ≤ ‖f‖ + ρRaw f x := by
      refine ae_nonneg_of_forall_setIntegral_nonneg ((integrable_const ‖f‖).add (hρRaw_int f))
        fun A hA _ ↦ ?_
      rw [integral_add (integrable_const ‖f‖).integrableOn (hρRaw_int f).integrableOn,
        hρRaw_setInt f A hA, setIntegral_const, smul_eq_mul]
      have h1 :
          ∫ _ in Prod.fst ⁻¹' A, -‖f‖ ∂μ' ≤
            ∫ p in Prod.fst ⁻¹' A, f p.2 ∂μ' :=
        setIntegral_mono_on (integrable_const (-‖f‖)).integrableOn
          (integrable_comp_snd μ' f).integrableOn (measurable_fst hA)
          fun p _ ↦ (abs_le.mp (ContinuousMap.norm_coe_le_norm f p.2)).1
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, ← Measure.map_apply
        measurable_fst hA, hmarg] at h1
      change 0 ≤ m.real A * ‖f‖ + ∫ p in Prod.fst ⁻¹' A, f p.2 ∂μ'
      rw [Measure.real_def]
      linarith
    filter_upwards [hle, hge] with x hx1 hx2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- Measurable full-measure set `Ω₀` where `ρRaw` is 1-Lipschitz, `ℚ`-linear, and normalized
  let Ω_add : Set Ω :=
    ⋂ d₁ : D₀, ⋂ d₂ : D₀,
      {x | ρRaw (d₁.1 + d₂.1) x = ρRaw d₁.1 x + ρRaw d₂.1 x}
  let Ω_smul : Set Ω :=
    ⋂ q : ℚ, ⋂ d : D₀, {x | ρRaw ((q : ℝ) • d.1) x = (q : ℝ) * ρRaw d.1 x}
  let Ω_one : Set Ω := {x | ρRaw 1 x = 1}
  let Ω_bnd : Set Ω := ⋂ d : D₀, {x | |ρRaw d.1 x| ≤ ‖d.1‖}
  let Ω₀ : Set Ω := Ω_add ∩ Ω_smul ∩ Ω_one ∩ Ω_bnd
  have hΩ₀_meas : MeasurableSet Ω₀ := by
    refine (((MeasurableSet.iInter fun d₁ ↦ MeasurableSet.iInter fun d₂ ↦
      measurableSet_eq_fun (hρRaw_meas _) ((hρRaw_meas _).add (hρRaw_meas _))).inter
      (MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun d ↦
      measurableSet_eq_fun (hρRaw_meas _) (measurable_const.mul (hρRaw_meas _)))).inter
      (measurableSet_eq_fun (hρRaw_meas 1) measurable_const)).inter
      (MeasurableSet.iInter fun d ↦
        measurableSet_le (continuous_abs.measurable.comp (hρRaw_meas d.1)) measurable_const)
  have hΩ₀_ae : ∀ᵐ x ∂m, x ∈ Ω₀ := by
    have h1 : ∀ᵐ x ∂m, x ∈ Ω_add := by
      simp only [Ω_add, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ae_all_iff.mpr fun d₁ ↦ ae_all_iff.mpr fun d₂ ↦ hae_add d₁.1 d₂.1
    have h2 : ∀ᵐ x ∂m, x ∈ Ω_smul := by
      simp only [Ω_smul, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ae_all_iff.mpr fun q ↦ ae_all_iff.mpr fun d ↦ hae_smul q d.1
    have h3 : ∀ᵐ x ∂m, x ∈ Ω_one := hae_one
    have h4 : ∀ᵐ x ∂m, x ∈ Ω_bnd := by
      simp only [Ω_bnd, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ae_all_iff.mpr fun d ↦ hae_bound d.1
    filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
    exact ⟨⟨⟨hx1, hx2⟩, hx3⟩, hx4⟩
  -- Extend `d ↦ ρRaw d.1 x` from `D₀` to `StateSpace Z` for every `x ∈ Ω₀`
  have hlip : ∀ (x : Ω), x ∈ Ω₀ →
      LipschitzWith 1 (fun d : D₀ ↦ ρRaw d.1 x) := fun x hx ↦
    LipschitzWith.of_dist_le_mul fun d₁ d₂ ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq, dist_eq_norm]
      have hadd : ∀ a b : D₀, ρRaw (a + b).1 x = ρRaw a.1 x + ρRaw b.1 x := fun a b ↦
        Set.mem_iInter.mp (Set.mem_iInter.mp hx.1.1.1 a) b
      have hqsmul : ∀ (q : ℚ) (d : D₀),
          ρRaw ((q : ℝ) • d.1) x = (q : ℝ) * ρRaw d.1 x := fun q d ↦
        Set.mem_iInter.mp (Set.mem_iInter.mp hx.1.1.2 q) d
      have hneg : ρRaw (-d₂.1) x = -ρRaw d₂.1 x := by
        simpa [neg_one_smul] using hqsmul (-1 : ℚ) d₂
      have hsub : ρRaw (d₁.1 - d₂.1) x = ρRaw d₁.1 x - ρRaw d₂.1 x := by
        have h := hadd d₁ ⟨-d₂.1, D₀.neg_mem d₂.2⟩
        have heq : (d₁ + ⟨-d₂.1, D₀.neg_mem d₂.2⟩ : D₀).1 = d₁.1 - d₂.1 :=
          (sub_eq_add_neg d₁.1 d₂.1).symm
        rw [heq, hneg, ← sub_eq_add_neg] at h
        exact h
      rw [← hsub]
      exact Set.mem_iInter.mp hx.2 ⟨d₁.1 - d₂.1, D₀.sub_mem d₁.2 d₂.2⟩
  let mkState : ∀ x : Ω, x ∈ Ω₀ → StateSpace Z := fun x hx ↦
    let gD : D₀ → ℝ := fun d ↦ ρRaw d.1 x
    have hadd : ∀ d₁ d₂ : D₀, gD (d₁ + d₂) = gD d₁ + gD d₂ := fun d₁ d₂ ↦
      Set.mem_iInter.mp (Set.mem_iInter.mp hx.1.1.1 d₁) d₂
    have hqsmul : ∀ (q : ℚ) (d : D₀),
        gD ⟨(q : ℝ) • d.1, D₀.smul_mem q d.2⟩ = (q : ℝ) * gD d :=
      fun q d ↦ Set.mem_iInter.mp (Set.mem_iInter.mp hx.1.1.2 q) d
    have hone : gD ⟨1, h1_mem_D₀⟩ = 1 := hx.1.2
    have hbnd : ∀ d : D₀, |gD d| ≤ ‖d.1‖ := fun d ↦ Set.mem_iInter.mp hx.2 d
    let F : C(Z, ℝ) → ℝ := hD₀_dense.extend gD
    have hF_uc : UniformContinuous F :=
      hD₀_dense.uniformContinuous_extend (hlip x hx).uniformContinuous
    have hF_cont : Continuous F := hF_uc.continuous
    have hF_eq : ∀ d : D₀, F d.1 = gD d := fun d ↦
      hD₀_dense.extend_of_ind (hlip x hx).uniformContinuous d
    have hF_add : ∀ f₁ f₂ : C(Z, ℝ),
        F (f₁ + f₂) = F f₁ + F f₂ := fun f₁ f₂ ↦ by
      have h_eq : Set.EqOn (fun p : C(Z, ℝ) × C(Z, ℝ) ↦ F (p.1 + p.2))
          (fun p ↦ F p.1 + F p.2) ((D₀ : Set C(Z, ℝ)) ×ˢ (D₀ : Set C(Z, ℝ))) := by
        rintro ⟨d₁, d₂⟩ ⟨hd₁, hd₂⟩
        change F ((⟨d₁, hd₁⟩ + ⟨d₂, hd₂⟩ : D₀).1) = F d₁ + F d₂
        rw [hF_eq, hF_eq ⟨d₁, hd₁⟩, hF_eq ⟨d₂, hd₂⟩, hadd]
      exact congrFun ((hF_cont.comp continuous_add).ext_on (hD₀_dense.prod hD₀_dense)
        ((hF_cont.comp continuous_fst).add (hF_cont.comp continuous_snd)) h_eq) (f₁, f₂)
    have hF_smul : ∀ (c : ℝ) (f : C(Z, ℝ)), F (c • f) = c * F f := fun c f ↦ by
      have hq : ∀ (q : ℚ), F ((q : ℝ) • f) = (q : ℝ) * F f := fun q ↦ by
        have h_eq : Set.EqOn (fun g : C(Z, ℝ) ↦ F ((q : ℝ) • g))
            (fun g ↦ (q : ℝ) * F g) (D₀ : Set C(Z, ℝ)) := fun d hd ↦ by
          change F (⟨(q : ℝ) • d, D₀.smul_mem q hd⟩ : D₀).1 = (q : ℝ) * F d
          rw [hF_eq, hF_eq ⟨d, hd⟩]
          exact hqsmul q ⟨d, hd⟩
        exact congrFun ((hF_cont.comp (continuous_const_smul (q : ℝ))).ext_on hD₀_dense
          (continuous_const.mul hF_cont) h_eq) f
      have h_eq : Set.EqOn (fun r : ℝ ↦ F (r • f)) (fun r : ℝ ↦ r * F f)
          (Set.range ((↑) : ℚ → ℝ)) := by
        rintro _ ⟨q, rfl⟩; exact hq q
      exact congrFun ((hF_cont.comp (continuous_id.smul continuous_const)).ext_on
        Rat.denseRange_cast (continuous_id.mul continuous_const) h_eq) c
    have hF_bnd : ∀ f : C(Z, ℝ), |F f| ≤ ‖f‖ := fun f ↦ by
      have hclosed : IsClosed {g : C(Z, ℝ) | |F g| ≤ ‖g‖} :=
        isClosed_le hF_cont.abs continuous_norm
      have hsub : (D₀ : Set C(Z, ℝ)) ⊆ {g : C(Z, ℝ) | |F g| ≤ ‖g‖} := fun d hd ↦ by
        change |F (⟨d, hd⟩ : D₀).1| ≤ ‖d‖
        rw [hF_eq]
        exact hbnd ⟨d, hd⟩
      have huniv : Set.univ ⊆ {g : C(Z, ℝ) | |F g| ≤ ‖g‖} := by
        rw [← hD₀_dense.closure_eq]
        exact closure_minimal hsub hclosed
      exact huniv (Set.mem_univ f)
    let L : StrongDual ℝ C(Z, ℝ) :=
      LinearMap.mkContinuous
        { toFun := F
          map_add' := hF_add
          map_smul' := hF_smul }
        1 fun f ↦ by rw [one_mul, Real.norm_eq_abs]; exact hF_bnd f
    have hL_norm : ‖L‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
    have hL_one : L 1 = 1 := (hF_eq ⟨1, h1_mem_D₀⟩).trans hone
    ⟨WeakDual.toStrongDual.symm L,
      mem_stateSpace_iff.mpr
        ⟨fun f hf ↦ pos_of_norm_le_one_of_apply_one hL_norm hL_one hf, hL_one⟩⟩
  have hmkState_eq : ∀ (x : Ω) (hx : x ∈ Ω₀) (d : D₀),
      (mkState x hx).1 d.1 = ρRaw d.1 x := fun x hx d ↦
    hD₀_dense.extend_of_ind (hlip x hx).uniformContinuous d
  let z₀ : Z := Classical.arbitrary Z
  let φ : Ω → StateSpace Z := fun x ↦ if hx : x ∈ Ω₀ then mkState x hx else evalState z₀
  have hφ_meas : Measurable φ := by
    have hemb : MeasurableEmbedding (stateEvalOn (Z := Z) (D₀ : Set C(Z, ℝ))) :=
      (isClosedEmbedding_stateEvalOn hD₀_dense).measurableEmbedding
    rw [← hemb.measurable_comp_iff]
    refine measurable_pi_iff.mpr fun d ↦ ?_
    have hfun : (fun x : Ω ↦ (φ x).1 d.1) =
        Ω₀.piecewise (ρRaw d.1) (fun _ ↦ d.1 z₀) := by
      ext x
      by_cases hx : x ∈ Ω₀
      · simp only [φ, hx, ↓reduceDIte, Set.piecewise_eq_of_mem _ _ _ hx, hmkState_eq x hx d]
      · simp only [φ, hx, ↓reduceDIte, Set.piecewise_eq_of_notMem _ _ _ hx, evalState_apply]
    change Measurable (fun x : Ω ↦ stateEvalOn (D₀ : Set C(Z, ℝ)) (φ x) d)
    simp only [stateEvalOn_apply]
    rw [hfun]
    exact Measurable.piecewise hΩ₀_meas (hρRaw_meas d.1) measurable_const
  have hφ_setInt_D : ∀ (d : D₀) (A : Set Ω), MeasurableSet A →
      ∫ x in A, (φ x).1 d.1 ∂m = ∫ p in Prod.fst ⁻¹' A, d.1 p.2 ∂μ' :=
    fun d A hA ↦ by
      have hae : (fun x : Ω ↦ (φ x).1 d.1) =ᵐ[m] ρRaw d.1 := by
        filter_upwards [hΩ₀_ae] with x hx
        have hx' : x ∈ Ω₀ := hx
        change (if h : x ∈ Ω₀ then mkState x h else evalState z₀).1 d.1 = ρRaw d.1 x
        simp only [hx', ↓reduceDIte, hmkState_eq x hx' d]
      rw [setIntegral_congr_ae hA (hae.mono fun x hx _ ↦ hx), hρRaw_setInt d.1 A hA]
  refine ⟨φ, hφ_meas, fun f A hA ↦ ?_⟩
  have hφ_int : ∀ g : C(Z, ℝ), Integrable (fun x : Ω ↦ (φ x).1 g) m := fun g ↦ by
    have hcont_ev : Continuous (fun μ : StateSpace Z ↦ μ.1 g) :=
      (WeakBilin.eval_continuous (topDualPairing ℝ C(Z, ℝ)) g).comp continuous_subtype_val
    have hmeas : Measurable (fun x : Ω ↦ (φ x).1 g) := hcont_ev.measurable.comp hφ_meas
    refine Integrable.of_bound hmeas.aestronglyMeasurable ‖g‖ (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs]; exact abs_stateSpace_apply_le (φ x) g
  have hsub_bound : ∀ (g : C(Z, ℝ)),
      |∫ x in A, (φ x).1 f ∂m - ∫ p in Prod.fst ⁻¹' A, f p.2 ∂μ'| ≤
        |∫ x in A, (φ x).1 g ∂m - ∫ p in Prod.fst ⁻¹' A, g p.2 ∂μ'| +
        2 * ‖f - g‖ := fun g ↦ by
    have h1 : |∫ x in A, (φ x).1 f ∂m - ∫ x in A, (φ x).1 g ∂m| ≤ ‖f - g‖ := by
      rw [← integral_sub (hφ_int f).integrableOn (hφ_int g).integrableOn]
      calc |∫ x in A, ((φ x).1 f - (φ x).1 g) ∂m|
          ≤ ∫ x in A, |(φ x).1 (f - g)| ∂m := by
            simpa [map_sub] using
              abs_integral_le_integral_abs (f := fun x ↦ (φ x).1 f - (φ x).1 g)
                (μ := m.restrict A)
        _ ≤ ∫ _ in A, ‖f - g‖ ∂m :=
            setIntegral_mono_on
              ((hφ_int (f - g)).abs.integrableOn)
              (integrable_const _).integrableOn hA fun x _ ↦
                abs_stateSpace_apply_le (φ x) (f - g)
        _ = m.real A * ‖f - g‖ := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ 1 * ‖f - g‖ := mul_le_mul_of_nonneg_right (by
            have : m A ≤ 1 := (measure_mono (Set.subset_univ A)).trans (by simp)
            rw [Measure.real_def]
            exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)) (norm_nonneg _)
        _ = ‖f - g‖ := one_mul _
    have h2 :
        |∫ p in Prod.fst ⁻¹' A, f p.2 ∂μ' - ∫ p in Prod.fst ⁻¹' A, g p.2 ∂μ'| ≤
          ‖f - g‖ := by
      have hi_f : IntegrableOn (fun p : Ω × Z ↦ f p.2) (Prod.fst ⁻¹' A) μ' :=
        (integrable_comp_snd μ' f).integrableOn
      have hi_g : IntegrableOn (fun p : Ω × Z ↦ g p.2) (Prod.fst ⁻¹' A) μ' :=
        (integrable_comp_snd μ' g).integrableOn
      rw [← integral_sub hi_f hi_g]
      calc |∫ p in Prod.fst ⁻¹' A, (f p.2 - g p.2) ∂μ'|
          ≤ ∫ p in Prod.fst ⁻¹' A, |f p.2 - g p.2| ∂μ' :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _ in Prod.fst ⁻¹' A, ‖f - g‖ ∂μ' :=
            setIntegral_mono_on ((hi_f.sub hi_g).abs) (integrable_const _).integrableOn
              (measurable_fst hA) fun p _ ↦
              ContinuousMap.norm_coe_le_norm (f - g) p.2
        _ = μ'.real (Prod.fst ⁻¹' A) * ‖f - g‖ := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ 1 * ‖f - g‖ := mul_le_mul_of_nonneg_right (by
            have : μ' (Prod.fst ⁻¹' A) ≤ 1 :=
              (measure_mono (Set.subset_univ _)).trans (by simp)
            rw [Measure.real_def]
            exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)) (norm_nonneg _)
        _ = ‖f - g‖ := one_mul _
    have htri := abs_sub_le (∫ x in A, (φ x).1 f ∂m - ∫ p in Prod.fst ⁻¹' A, f p.2 ∂μ')
      (∫ x in A, (φ x).1 g ∂m - ∫ p in Prod.fst ⁻¹' A, g p.2 ∂μ') 0
    rw [sub_zero, sub_zero] at htri
    have hsplit : (∫ x in A, (φ x).1 f ∂m - ∫ p in Prod.fst ⁻¹' A, f p.2 ∂μ') -
        (∫ x in A, (φ x).1 g ∂m - ∫ p in Prod.fst ⁻¹' A, g p.2 ∂μ') =
        (∫ x in A, (φ x).1 f ∂m - ∫ x in A, (φ x).1 g ∂m) -
        (∫ p in Prod.fst ⁻¹' A, f p.2 ∂μ' -
          ∫ p in Prod.fst ⁻¹' A, g p.2 ∂μ') := by ring
    have hdiff :
        |(∫ x in A, (φ x).1 f ∂m - ∫ p in Prod.fst ⁻¹' A, f p.2 ∂μ') -
          (∫ x in A, (φ x).1 g ∂m - ∫ p in Prod.fst ⁻¹' A, g p.2 ∂μ')| ≤
          2 * ‖f - g‖ := by
      rw [hsplit]
      exact (abs_sub _ _).trans (by linarith)
    linarith
  refine eq_of_abs_sub_nonpos (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  rw [zero_add]
  obtain ⟨d, hd_dist, hd_mem⟩ := Metric.dense_iff.mp hD₀_dense f (ε / 2) (half_pos hε)
  have h0 : ∫ x in A, (φ x).1 d ∂m - ∫ p in Prod.fst ⁻¹' A, d p.2 ∂μ' = 0 :=
    sub_eq_zero.mpr (hφ_setInt_D ⟨d, hd_mem⟩ A hA)
  have hb := hsub_bound d
  rw [h0, abs_zero, zero_add] at hb
  have hnorm : ‖f - d‖ < ε / 2 := by
    rw [← dist_eq_norm, dist_comm]
    exact hd_dist
  linarith

private lemma measurable_cocycleInducedSMul_of_fibers
    {G Ω Q Z : Type*} [MeasurableSpace Ω] [Countable Q]
    [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [SMul G Ω] [SMul Q Z] [ContinuousConstSMul Q Z]
    (c : G → Ω → Q) (g : G) (hg_meas : Measurable (fun x : Ω ↦ g • x))
    (hc_meas : ∀ q : Q, MeasurableSet {x : Ω | c g x = q}) :
    Measurable (cocycleInducedSMul c g : Ω × Z → Ω × Z) := by
  refine Measurable.prodMk (hg_meas.comp measurable_fst) ?_
  intro S hS
  have hpre : (fun p : Ω × Z ↦ c g p.1 • p.2) ⁻¹' S =
      ⋃ q : Q, {x : Ω | c g x = q} ×ˢ ((fun z : Z ↦ q • z) ⁻¹' S) := by
    ext ⟨x, z⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨c g x, rfl, h⟩, fun ⟨q, hq, h⟩ ↦ hq ▸ h⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun q ↦
    (hc_meas q).prod ((continuous_const_smul q).measurable hS)

/-- Almost-everywhere cocycle equivariance of a disintegration `φ : Ω → StateSpace Z` under any
`g : G` preserving `m` on `Ω` and preserving `μ'` on `Ω × Z` via `cocycleInducedSMul c g`. -/
public theorem state_disintegration_equivariant
    {G Ω Q Z : Type*} [Group G] [MulAction G Ω] [MeasurableSpace Ω] (m : Measure Ω)
    [IsFiniteMeasure m]
    [Group Q] [Countable Q] [MulAction Q Z]
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [BorelSpace Z] [ContinuousConstSMul Q Z]
    (c : G → Ω → Q) (hc_one : ∀ x : Ω, c 1 x = 1)
    (hc_mul : ∀ g₁ g₂ : G, ∀ x : Ω, c (g₁ * g₂) x = c g₁ (g₂ • x) * c g₂ x)
    {μ' : Measure (Ω × Z)} {φ : Ω → StateSpace Z} (hφ_meas : Measurable φ)
    (hφ : ∀ (f : C(Z, ℝ)) (A : Set Ω), MeasurableSet A →
      ∫ x in A, (φ x).1 f ∂m = ∫ p in Prod.fst ⁻¹' A, f p.2 ∂μ')
    {g : G} (hm_pres : MeasurePreserving (fun x : Ω ↦ g • x) m m)
    (hg_inv_meas : Measurable (fun x : Ω ↦ g⁻¹ • x))
    (hc_meas : ∀ q : Q, MeasurableSet {x : Ω | c g x = q})
    (hc_inv_meas : ∀ q : Q, MeasurableSet {x : Ω | c g⁻¹ x = q})
    (hg : μ'.map (cocycleInducedSMul c g) = μ') :
    ∀ᵐ x ∂m, φ (g • x) = c g x • φ x := by
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense C(Z, ℝ)
  have _ : Countable S := hSc.to_subtype
  suffices hS : ∀ f : S, ∀ᵐ x ∂m, (φ (g • x)).1 f.1 = (c g x • φ x).1 f.1 by
    filter_upwards [ae_all_iff.mpr hS] with x hx
    exact injective_stateEvalOn hSd (funext fun s ↦ by
      simpa only [stateEvalOn_apply] using hx s)
  intro f
  let U : Q → Set Ω := fun q ↦ {x : Ω | c g x = q}
  have hU_ae : ∀ q : Q, ∀ᵐ x ∂m, x ∈ U q → (φ (g • x)).1 f.1 = (c g x • φ x).1 f.1 := fun q ↦ by
    have hφ_int : ∀ h : C(Z, ℝ), Integrable (fun x : Ω ↦ (φ x).1 h) m := fun h ↦ by
      have hcont_ev : Continuous (fun μ : StateSpace Z ↦ μ.1 h) :=
        (WeakBilin.eval_continuous (topDualPairing ℝ C(Z, ℝ)) h).comp continuous_subtype_val
      have hm : Measurable (fun x : Ω ↦ (φ x).1 h) := hcont_ev.measurable.comp hφ_meas
      refine Integrable.of_bound hm.aestronglyMeasurable ‖h‖ (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs]; exact abs_stateSpace_apply_le (φ x) h
    have hleft_int : Integrable (fun x : Ω ↦ (φ (g • x)).1 f.1) m := by
      have hcont_ev : Continuous (fun μ : StateSpace Z ↦ μ.1 f.1) :=
        (WeakBilin.eval_continuous (topDualPairing ℝ C(Z, ℝ)) f.1).comp continuous_subtype_val
      have hm : Measurable (fun x : Ω ↦ (φ (g • x)).1 f.1) :=
        hcont_ev.measurable.comp (hφ_meas.comp hm_pres.measurable)
      refine Integrable.of_bound hm.aestronglyMeasurable ‖f.1‖ (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs]; exact abs_stateSpace_apply_le (φ (g • x)) f.1
    have hres_eq : (fun x : Ω ↦ (φ (g • x)).1 f.1) =ᵐ[m.restrict (U q)]
        (fun x : Ω ↦ (φ x).1 (stateCompSMul q f.1)) := by
      refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
        (fun _ _ _ ↦ hleft_int.restrict.integrableOn)
        (fun _ _ _ ↦ (hφ_int (stateCompSMul q f.1)).restrict.integrableOn)
        fun A hA _ ↦ ?_
      rw [Measure.restrict_restrict hA]
      let B := A ∩ U q
      have hB : MeasurableSet B := hA.inter (hc_meas q)
      let τX : Ω ≃ᵐ Ω :=
        { toFun := fun x ↦ g • x
          invFun := fun x ↦ g⁻¹ • x
          left_inv := inv_smul_smul g
          right_inv := smul_inv_smul g
          measurable_toFun := hm_pres.measurable
          measurable_invFun := hg_inv_meas }
      have hτX_map : m.map τX = m := hm_pres.map_eq
      have hgB_meas : MeasurableSet (τX '' B) :=
        τX.measurableEmbedding.measurableSet_image.mpr hB
      have h1 : ∫ x in B, (φ (g • x)).1 f.1 ∂m = ∫ y in τX '' B, (φ y).1 f.1 ∂m := by
        have hpre : τX ⁻¹' (τX '' B) = B := Set.preimage_image_eq B τX.injective
        conv_rhs => rw [← hτX_map]
        rw [τX.measurableEmbedding.setIntegral_map (s := τX '' B), hpre]
        rfl
      have h2 : ∫ y in τX '' B, (φ y).1 f.1 ∂m =
          ∫ p in Prod.fst ⁻¹' (τX '' B), f.1 p.2 ∂μ' :=
        hφ f.1 (τX '' B) hgB_meas
      let τP : (Ω × Z) ≃ᵐ (Ω × Z) :=
        { toFun := cocycleInducedSMul c g
          invFun := cocycleInducedSMul c g⁻¹
          left_inv p := by
            rw [← cocycleInducedSMul_mul c hc_mul, inv_mul_cancel,
              cocycleInducedSMul_one c hc_one]
          right_inv p := by
            rw [← cocycleInducedSMul_mul c hc_mul, mul_inv_cancel,
              cocycleInducedSMul_one c hc_one]
          measurable_toFun :=
            measurable_cocycleInducedSMul_of_fibers c g hm_pres.measurable hc_meas
          measurable_invFun :=
            measurable_cocycleInducedSMul_of_fibers c g⁻¹ hg_inv_meas hc_inv_meas }
      have hpreP : τP ⁻¹' (Prod.fst ⁻¹' (τX '' B)) = Prod.fst ⁻¹' B := by
        ext ⟨x, z⟩
        change (cocycleInducedSMul c g (x, z)).1 ∈ τX '' B ↔ x ∈ B
        simp only [cocycleInducedSMul_fst, Set.mem_image, τX, MeasurableEquiv.coe_mk,
          Equiv.coe_fn_mk]
        constructor
        · rintro ⟨x', hx', hxx⟩
          exact (smul_left_cancel g hxx) ▸ hx'
        · intro hx; exact ⟨x, hx, rfl⟩
      have h3 : ∫ p in Prod.fst ⁻¹' (τX '' B), f.1 p.2 ∂μ' =
          ∫ p in Prod.fst ⁻¹' B, (stateCompSMul q f.1) p.2 ∂μ' := by
        have hτP_eq : (⇑τP : Ω × Z → Ω × Z) = cocycleInducedSMul c g := rfl
        conv_lhs => rw [← hg, ← hτP_eq]
        rw [τP.measurableEmbedding.setIntegral_map (s := Prod.fst ⁻¹' (τX '' B)), hpreP]
        refine setIntegral_congr_fun (measurable_fst hB) fun ⟨x, z⟩ hxz ↦ ?_
        have hq : c g x = q := hxz.2
        change f.1 (cocycleInducedSMul c g (x, z)).2 = stateCompSMul q f.1 z
        rw [cocycleInducedSMul_snd, stateCompSMul_apply, hq]
      rw [h1, h2, h3, ← hφ (stateCompSMul q f.1) B hB]
    have hres_ae : ∀ᵐ x ∂(m.restrict (U q)),
        (φ (g • x)).1 f.1 = (φ x).1 (stateCompSMul q f.1) := hres_eq
    rw [ae_restrict_iff' (hc_meas q)] at hres_ae
    filter_upwards [hres_ae] with x hx hxU
    have hq : c g x = q := hxU
    rw [smul_stateSpace_apply, hq]
    exact hx hxU
  filter_upwards [ae_all_iff.mpr hU_ae] with x hx
  exact hx (c g x) rfl

end Disintegration

end PaperLib.MeasureTheory
