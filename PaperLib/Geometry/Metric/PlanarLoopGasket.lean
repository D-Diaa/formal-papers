module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Completion
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Set.Card

/-!
# Planar Loop Ensembles, Winding Separation, and Prime-End Gasket Completions

This module develops the topological and metric infrastructure for collections of planar loops in
`ℂ`, their winding-number regions, non-crossing path metrics, prime-end metric completions, and
descending-diameter gasket cluster enumerations:

- **Planar loops and reparameterization distances**: `PlanarLoopGasket.PlanarLoop`
  (`C(Real.Angle, ℂ)`), `PlanarLoopGasket.loopTrace`, `PlanarLoopGasket.loopDiam`,
  `PlanarLoopGasket.IsOrientationPreservingCircleHomeo`,
  `PlanarLoopGasket.loopUnifModReparamDist` (`Δ_cur`), and
  `PlanarLoopGasket.loopEnsembleHausdorffDist` (`Δ_Hc`).
- **Topological winding numbers and loop regions**: `PlanarLoopGasket.loopWindingNumber` defined via
  `AddCircle.windingNumber` of the normalized `Real.Angle` argument loop, together with
  `PlanarLoopGasket.loopInside`, `PlanarLoopGasket.loopOutside`, path-invariance off the trace
  (`PlanarLoopGasket.loopWindingNumber_eq_of_path_disjoint`), slit-plane vanishing, and exact
  evaluations on `PlanarLoopGasket.unitCircleLoop`.
- **Admissible non-crossing paths and prime-end completions**:
  `PlanarLoopGasket.IsAdmissibleLoopPath`, `PlanarLoopGasket.loopPathEDist`,
  `PlanarLoopGasket.OffLoopPoint`, `PlanarLoopGasket.PrimeEndSpace` (`UniformSpace.Completion`),
  `1`-Lipschitz projection `PlanarLoopGasket.primeEndProj`, gasket cluster closures
  `PlanarLoopGasket.gasketClusters`, descending-diameter enumeration
  `PlanarLoopGasket.descendingDiamSeq`, and a concrete boundary-splitting witness proving the
  existence of two distinct prime ends of `unitCircleLoop` projecting to `-1 : ℂ`.

## Main declarations

- `PlanarLoopGasket.PlanarLoop`, `PlanarLoopGasket.loopTrace`, `PlanarLoopGasket.loopDiam`,
  `PlanarLoopGasket.loopUnifModReparamDist`, `PlanarLoopGasket.loopEnsembleHausdorffEDist`,
  `PlanarLoopGasket.loopEnsembleHausdorffDist`,
  `PlanarLoopGasket.abs_loopDiam_sub_le_two_mul_loopUnifModReparamDist`,
  `PlanarLoopGasket.loopEnsembleHausdorffDist_empty_unitCircleLoop`,
  `PlanarLoopGasket.exists_nonconstant_lipschitz_loopEnsembleHausdorffDist`.
- `PlanarLoopGasket.loopWindingNumber`, `PlanarLoopGasket.loopInside`,
  `PlanarLoopGasket.loopOutside`, `PlanarLoopGasket.loopWindingNumber_eq_of_path_disjoint`,
  `PlanarLoopGasket.unitCircleLoop`, `PlanarLoopGasket.loopWindingNumber_unitCircleLoop_of_norm_lt`.
- `PlanarLoopGasket.IsAdmissibleLoopPath`, `PlanarLoopGasket.loopPathEDist`,
  `PlanarLoopGasket.OffLoopPoint`, `PlanarLoopGasket.PrimeEndSpace`,
  `PlanarLoopGasket.primeEndProj`, `PlanarLoopGasket.lipschitzWith_primeEndProj`,
  `PlanarLoopGasket.exists_distinct_primeEnds_same_proj_unitCircleLoop`.
- `PlanarLoopGasket.SameLoopCluster`, `PlanarLoopGasket.gasketClusters`,
  `PlanarLoopGasket.descendingDiamSeq`, `PlanarLoopGasket.descendingDiamSeq_antitone`.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology UniformSpace unitInterval
open scoped ENNReal NNReal Real

namespace PlanarLoopGasket

/-! ### Section 1: Planar Loops and Reparameterization Metrics -/

section PlanarLoops

private lemma two_mul_pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity

scoped instance instFactTwoMulPiPos : Fact ((0 : ℝ) < 2 * Real.pi) := ⟨two_mul_pi_pos⟩

scoped instance instCompactSpaceAngle : CompactSpace Real.Angle :=
  inferInstanceAs (CompactSpace (AddCircle (2 * Real.pi)))

/-- Continuous planar loop parameterized by `Real.Angle = AddCircle (2 * π)`. -/
abbrev PlanarLoop : Type := C(Real.Angle, ℂ)

/-- Image trace `γ(𝕊¹) ⊆ ℂ` of a planar loop `γ`. -/
def loopTrace (γ : PlanarLoop) : Set ℂ := range γ

/-- Definitional formula for `PlanarLoopGasket.loopTrace`. -/
lemma loopTrace_def (γ : PlanarLoop) : loopTrace γ = range γ := by rfl

/-- Membership characterization for `PlanarLoopGasket.loopTrace`. -/
@[simp, grind =]
lemma mem_loopTrace_iff {γ : PlanarLoop} {z : ℂ} : z ∈ loopTrace γ ↔ ∃ θ : Real.Angle, γ θ = z := by
  rfl

/-- `loopTrace γ` is compact for every `γ : PlanarLoop`. -/
lemma isCompact_loopTrace (γ : PlanarLoop) : IsCompact (loopTrace γ) :=
  isCompact_range γ.continuous

/-- `loopTrace γ` is nonempty for every `γ : PlanarLoop`. -/
lemma loopTrace_nonempty (γ : PlanarLoop) : (loopTrace γ).Nonempty :=
  range_nonempty γ

/-- Euclidean diameter `diam(γ(𝕊¹))` of a planar loop `γ`. -/
def loopDiam (γ : PlanarLoop) : ℝ := Metric.diam (loopTrace γ)

/-- Definitional formula for `PlanarLoopGasket.loopDiam`. -/
lemma loopDiam_def (γ : PlanarLoop) : loopDiam γ = Metric.diam (loopTrace γ) := by rfl

/-- Nonnegativity of `loopDiam γ`. -/
lemma loopDiam_nonneg (γ : PlanarLoop) : 0 ≤ loopDiam γ := Metric.diam_nonneg

/-- Fundamental cycle `t ↦ (2π t : Real.Angle)` generating `π₁(Real.Angle, 0)`. -/
def fundamentalAngleCycle : Path (0 : Real.Angle) (0 : Real.Angle) :=
  AddCircle.zsmulLoop (2 * Real.pi) 0 1

lemma fundamentalAngleCycle_zero : fundamentalAngleCycle 0 = (0 : Real.Angle) :=
  fundamentalAngleCycle.source

lemma fundamentalAngleCycle_one : fundamentalAngleCycle 1 = (0 : Real.Angle) :=
  fundamentalAngleCycle.target

/-- Normalized basepoint-`0` cycle induced by a circle homeomorphism `ψ`. -/
def homeoAngleCycle (ψ : Real.Angle ≃ₜ Real.Angle) : Path (0 : Real.Angle) (0 : Real.Angle) where
  toFun t := ψ (fundamentalAngleCycle t) - ψ 0
  source' := by rw [fundamentalAngleCycle_zero, sub_self]
  target' := by rw [fundamentalAngleCycle_one, sub_self]
  continuous_toFun := (ψ.continuous.comp fundamentalAngleCycle.continuous).sub continuous_const

/-- A circle homeomorphism `ψ : Real.Angle ≃ₜ Real.Angle` is orientation-preserving if it maps the
fundamental cycle (translated back to basepoint `0`) to a loop of winding degree `+1`. -/
def IsOrientationPreservingCircleHomeo (ψ : Real.Angle ≃ₜ Real.Angle) : Prop :=
  @AddCircle.windingNumber (2 * Real.pi) instFactTwoMulPiPos 0 (.of (.mk (homeoAngleCycle ψ))) = 1

/-- Definitional unfolding of `IsOrientationPreservingCircleHomeo`. -/
lemma isOrientationPreservingCircleHomeo_iff (ψ : Real.Angle ≃ₜ Real.Angle) :
    IsOrientationPreservingCircleHomeo ψ ↔
      @AddCircle.windingNumber (2 * Real.pi) instFactTwoMulPiPos 0
        (.of (.mk (homeoAngleCycle ψ))) = 1 := by
  rfl

/-- The identity homeomorphism on `Real.Angle` is orientation-preserving. -/
@[simp, grind ←]
lemma isOrientationPreservingCircleHomeo_refl :
    IsOrientationPreservingCircleHomeo (Homeomorph.refl Real.Angle) := by
  rw [isOrientationPreservingCircleHomeo_iff]
  have hp : homeoAngleCycle (Homeomorph.refl Real.Angle) =
      AddCircle.zsmulLoop (2 * Real.pi) 0 1 := by
    ext t
    change fundamentalAngleCycle t - 0 = (AddCircle.zsmulLoop (2 * Real.pi) 0 1) t
    rw [sub_zero]
    rfl
  rw [hp]
  simpa using AddCircle.windingNumber_zsmulLoop (p := 2 * Real.pi) 0 1

/-- Uniform distance modulo orientation-preserving reparameterization `Δ_cur(γ₁, γ₂)`. -/
def loopUnifModReparamDist (γ₁ γ₂ : PlanarLoop) : ℝ :=
  sInf {r : ℝ | ∃ ψ : Real.Angle ≃ₜ Real.Angle,
    IsOrientationPreservingCircleHomeo ψ ∧ dist (γ₁.comp ⟨ψ, ψ.continuous⟩) γ₂ = r}

/-- Definitional formula for `PlanarLoopGasket.loopUnifModReparamDist`. -/
lemma loopUnifModReparamDist_def (γ₁ γ₂ : PlanarLoop) :
    loopUnifModReparamDist γ₁ γ₂ =
      sInf {r : ℝ | ∃ ψ : Real.Angle ≃ₜ Real.Angle,
        IsOrientationPreservingCircleHomeo ψ ∧ dist (γ₁.comp ⟨ψ, ψ.continuous⟩) γ₂ = r} := by
  rfl

/-- `loopUnifModReparamDist` is nonnegative. -/
lemma loopUnifModReparamDist_nonneg (γ₁ γ₂ : PlanarLoop) :
    0 ≤ loopUnifModReparamDist γ₁ γ₂ :=
  Real.sInf_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ dist_nonneg

/-- `loopUnifModReparamDist γ₁ γ₂` is bounded above by the uniform distance `dist γ₁ γ₂`. -/
lemma loopUnifModReparamDist_le_dist (γ₁ γ₂ : PlanarLoop) :
    loopUnifModReparamDist γ₁ γ₂ ≤ dist γ₁ γ₂ := by
  refine csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ dist_nonneg⟩
    ⟨Homeomorph.refl Real.Angle, isOrientationPreservingCircleHomeo_refl, ?_⟩
  have hcomp : γ₁.comp ⟨Homeomorph.refl Real.Angle, (Homeomorph.refl Real.Angle).continuous⟩ = γ₁ :=
    by ext θ; rfl
  rw [hcomp]

/-- Self-distance vanishes for `loopUnifModReparamDist`. -/
@[simp, grind =]
lemma loopUnifModReparamDist_self (γ : PlanarLoop) : loopUnifModReparamDist γ γ = 0 :=
  le_antisymm ((loopUnifModReparamDist_le_dist γ γ).trans_eq (dist_self γ))
    (loopUnifModReparamDist_nonneg γ γ)

/-- Loop diameter is `2`-Lipschitz with respect to `loopUnifModReparamDist`. -/
lemma abs_loopDiam_sub_le_two_mul_loopUnifModReparamDist (γ₁ γ₂ : PlanarLoop) :
    |loopDiam γ₁ - loopDiam γ₂| ≤ 2 * loopUnifModReparamDist γ₁ γ₂ := by
  have hle : ∀ γa γb : PlanarLoop, ∀ ψ : Real.Angle ≃ₜ Real.Angle,
      loopDiam γa ≤ loopDiam γb + 2 * dist (γa.comp ⟨ψ, ψ.continuous⟩) γb := by
    intro γa γb ψ
    rw [loopDiam_def, loopDiam_def]
    refine Metric.diam_le_of_forall_dist_le (by positivity) fun z₁ hz₁ z₂ hz₂ ↦ ?_
    obtain ⟨θ₁, rfl⟩ := hz₁
    obtain ⟨θ₂, rfl⟩ := hz₂
    let η₁ := ψ.symm θ₁
    let η₂ := ψ.symm θ₂
    have h1 : dist (γa θ₁) (γb η₁) ≤ dist (γa.comp ⟨ψ, ψ.continuous⟩) γb := by
      simpa [η₁] using
        (ContinuousMap.dist_apply_le_dist (f := γa.comp ⟨ψ, ψ.continuous⟩) (g := γb) η₁)
    have h2 : dist (γb η₂) (γa θ₂) ≤ dist (γa.comp ⟨ψ, ψ.continuous⟩) γb := by
      rw [dist_comm]
      simpa [η₂] using
        (ContinuousMap.dist_apply_le_dist (f := γa.comp ⟨ψ, ψ.continuous⟩) (g := γb) η₂)
    have hmid : dist (γb η₁) (γb η₂) ≤ Metric.diam (loopTrace γb) :=
      Metric.dist_le_diam_of_mem (isCompact_loopTrace γb).isBounded ⟨η₁, rfl⟩ ⟨η₂, rfl⟩
    linarith [dist_triangle (γa θ₁) (γb η₁) (γa θ₂), dist_triangle (γb η₁) (γb η₂) (γa θ₂)]
  have hbound : ∀ r ∈ {r : ℝ | ∃ ψ : Real.Angle ≃ₜ Real.Angle,
      IsOrientationPreservingCircleHomeo ψ ∧ dist (γ₁.comp ⟨ψ, ψ.continuous⟩) γ₂ = r},
      |loopDiam γ₁ - loopDiam γ₂| / 2 ≤ r := by
    rintro r ⟨ψ, _, rfl⟩
    have h12 := hle γ₁ γ₂ ψ
    have h21 : loopDiam γ₂ ≤ loopDiam γ₁ + 2 * dist (γ₁.comp ⟨ψ, ψ.continuous⟩) γ₂ := by
      have hψ := hle γ₂ γ₁ ψ.symm
      have hdist : dist (γ₂.comp ⟨ψ.symm, ψ.symm.continuous⟩) γ₁ =
          dist (γ₁.comp ⟨ψ, ψ.continuous⟩) γ₂ := by
        refine le_antisymm ?_ ?_
        · rw [ContinuousMap.dist_le dist_nonneg]
          intro θ
          rw [dist_comm]
          simpa using
            (ContinuousMap.dist_apply_le_dist (f := γ₁.comp ⟨ψ, ψ.continuous⟩) (g := γ₂)
              (ψ.symm θ))
        · rw [ContinuousMap.dist_le dist_nonneg]
          intro θ
          rw [dist_comm]
          simpa using
            (ContinuousMap.dist_apply_le_dist (f := γ₂.comp ⟨ψ.symm, ψ.symm.continuous⟩) (g := γ₁)
              (ψ θ))
      linarith
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), abs_le]
    constructor <;> linarith
  have hne : {r : ℝ | ∃ ψ : Real.Angle ≃ₜ Real.Angle,
      IsOrientationPreservingCircleHomeo ψ ∧ dist (γ₁.comp ⟨ψ, ψ.continuous⟩) γ₂ = r}.Nonempty :=
    ⟨dist γ₁ γ₂, Homeomorph.refl Real.Angle, isOrientationPreservingCircleHomeo_refl, by
      have hc :
          γ₁.comp ⟨Homeomorph.refl Real.Angle, (Homeomorph.refl Real.Angle).continuous⟩ = γ₁ :=
        by ext θ; rfl
      rw [hc]⟩
  have hle_inf := le_csInf hne hbound
  rw [loopUnifModReparamDist_def]
  linarith

/-- Extended Hausdorff discrepancy `Δ_Hc^∞(G₁, G₂) ∈ ℝ≥0∞` between ensembles of planar loops with
respect to `loopUnifModReparamDist`. Evaluates to `⊤` whenever one ensemble is empty and the other
is nonempty, or when no finite `δ` covers both directions. -/
def loopEnsembleHausdorffEDist (G₁ G₂ : Set PlanarLoop) : ℝ≥0∞ :=
  ⨅ (δ : ℝ≥0∞)
    (_ : (∀ γ₁ ∈ G₁, ∃ γ₂ ∈ G₂, ENNReal.ofReal (loopUnifModReparamDist γ₁ γ₂) ≤ δ) ∧
      (∀ γ₂ ∈ G₂, ∃ γ₁ ∈ G₁, ENNReal.ofReal (loopUnifModReparamDist γ₂ γ₁) ≤ δ)),
    δ

/-- Definitional formula for `PlanarLoopGasket.loopEnsembleHausdorffEDist`. -/
lemma loopEnsembleHausdorffEDist_def (G₁ G₂ : Set PlanarLoop) :
    loopEnsembleHausdorffEDist G₁ G₂ =
      ⨅ (δ : ℝ≥0∞)
        (_ : (∀ γ₁ ∈ G₁, ∃ γ₂ ∈ G₂, ENNReal.ofReal (loopUnifModReparamDist γ₁ γ₂) ≤ δ) ∧
          (∀ γ₂ ∈ G₂, ∃ γ₁ ∈ G₁, ENNReal.ofReal (loopUnifModReparamDist γ₂ γ₁) ≤ δ)),
        δ := by
  rfl

/-- Self-distance vanishes for `loopEnsembleHausdorffEDist`. -/
@[simp, grind =]
lemma loopEnsembleHausdorffEDist_self (G : Set PlanarLoop) :
    loopEnsembleHausdorffEDist G G = 0 := by
  refine le_antisymm ?_ bot_le
  refine iInf₂_le_of_le 0 ⟨fun γ hγ ↦ ⟨γ, hγ, by simp⟩, fun γ hγ ↦ ⟨γ, hγ, by simp⟩⟩ le_rfl

/-- Symmetry of `loopEnsembleHausdorffEDist`. -/
lemma loopEnsembleHausdorffEDist_symm (G₁ G₂ : Set PlanarLoop) :
    loopEnsembleHausdorffEDist G₁ G₂ = loopEnsembleHausdorffEDist G₂ G₁ := by
  rw [loopEnsembleHausdorffEDist_def, loopEnsembleHausdorffEDist_def]
  refine le_antisymm ?_ ?_ <;>
    exact le_iInf₂ fun δ hδ ↦ iInf₂_le_of_le δ ⟨hδ.2, hδ.1⟩ le_rfl

/-- `loopEnsembleHausdorffEDist` separates `∅` from every nonempty loop ensemble by `⊤`. -/
lemma loopEnsembleHausdorffEDist_empty_of_nonempty {G : Set PlanarLoop} (hG : G.Nonempty) :
    loopEnsembleHausdorffEDist ∅ G = ⊤ := by
  rw [loopEnsembleHausdorffEDist_def, iInf_eq_top]
  intro δ
  rw [iInf_eq_top]
  intro hδ
  obtain ⟨γ, hγ⟩ := hG
  obtain ⟨_, hmem, _⟩ := hδ.2 γ hγ
  exact hmem.elim

/-- Bounded `[0, 1]`-valued Hausdorff discrepancy `Δ_Hc(G₁, G₂) = min(Δ_Hc^∞(G₁, G₂), 1)` between
ensembles of planar loops with respect to `loopUnifModReparamDist`. Equals `1` whenever one ensemble
is empty and the other is nonempty. -/
def loopEnsembleHausdorffDist (G₁ G₂ : Set PlanarLoop) : ℝ :=
  (min (loopEnsembleHausdorffEDist G₁ G₂) 1).toReal

/-- Definitional formula for `PlanarLoopGasket.loopEnsembleHausdorffDist`. -/
lemma loopEnsembleHausdorffDist_def (G₁ G₂ : Set PlanarLoop) :
    loopEnsembleHausdorffDist G₁ G₂ = (min (loopEnsembleHausdorffEDist G₁ G₂) 1).toReal := by
  rfl

/-- Nonnegativity of `loopEnsembleHausdorffDist`. -/
lemma loopEnsembleHausdorffDist_nonneg (G₁ G₂ : Set PlanarLoop) :
    0 ≤ loopEnsembleHausdorffDist G₁ G₂ :=
  ENNReal.toReal_nonneg

/-- Uniform upper bound `loopEnsembleHausdorffDist G₁ G₂ ≤ 1`. -/
lemma loopEnsembleHausdorffDist_le_one (G₁ G₂ : Set PlanarLoop) :
    loopEnsembleHausdorffDist G₁ G₂ ≤ 1 := by
  rw [loopEnsembleHausdorffDist_def]
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (min_le_right _ (1 : ℝ≥0∞))

/-- Self-distance vanishes for `loopEnsembleHausdorffDist`. -/
@[simp, grind =]
lemma loopEnsembleHausdorffDist_self (G : Set PlanarLoop) :
    loopEnsembleHausdorffDist G G = 0 := by
  simp [loopEnsembleHausdorffDist_def]

/-- Symmetry of `loopEnsembleHausdorffDist`. -/
lemma loopEnsembleHausdorffDist_symm (G₁ G₂ : Set PlanarLoop) :
    loopEnsembleHausdorffDist G₁ G₂ = loopEnsembleHausdorffDist G₂ G₁ := by
  rw [loopEnsembleHausdorffDist_def, loopEnsembleHausdorffDist_def,
    loopEnsembleHausdorffEDist_symm]

/-- `loopEnsembleHausdorffDist` separates `∅` from every nonempty loop ensemble by `1`. -/
lemma loopEnsembleHausdorffDist_empty_of_nonempty {G : Set PlanarLoop} (hG : G.Nonempty) :
    loopEnsembleHausdorffDist ∅ G = 1 := by
  rw [loopEnsembleHausdorffDist_def, loopEnsembleHausdorffEDist_empty_of_nonempty hG]
  simp

/-- `loopEnsembleHausdorffDist` separates every nonempty loop ensemble from `∅` by `1`. -/
lemma loopEnsembleHausdorffDist_nonempty_empty {G : Set PlanarLoop} (hG : G.Nonempty) :
    loopEnsembleHausdorffDist G ∅ = 1 := by
  rw [loopEnsembleHausdorffDist_symm, loopEnsembleHausdorffDist_empty_of_nonempty hG]

end PlanarLoops

/-! ### Section 2: Topological Winding Number and Surrounded Regions -/

section WindingNumber

private lemma continuous_argAngle_sub {X : Type*} [TopologicalSpace X] {f : X → ℂ} {z : X → ℂ}
    (hf : Continuous f) (hz : Continuous z) (hne : ∀ x, f x ≠ z x) :
    Continuous (fun x ↦ (Complex.arg (f x - z x) : Real.Angle)) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hsub : Continuous (fun y ↦ f y - z y) := hf.sub hz
  have hc : ContinuousAt (fun w : ℂ ↦ (Complex.arg w : Real.Angle)) (f x - z x) :=
    Complex.continuousAt_arg_coe_angle (sub_ne_zero.mpr (hne x))
  exact ContinuousAt.comp (g := fun w : ℂ ↦ (Complex.arg w : Real.Angle))
    (f := fun y ↦ f y - z y) hc hsub.continuousAt

/-- Normalized basepoint-`0` angular path `t ↦ arg(γ(2πt) - z) - arg(γ(0) - z)` in `Real.Angle`
for `z ∉ loopTrace γ`. -/
def normAngleLoop (γ : PlanarLoop) (z : ℂ) (hz : z ∉ loopTrace γ) :
    Path (0 : Real.Angle) (0 : Real.Angle) where
  toFun t := (Complex.arg (γ (fundamentalAngleCycle t) - z) : Real.Angle) -
    (Complex.arg (γ 0 - z) : Real.Angle)
  source' := by rw [fundamentalAngleCycle_zero, sub_self]
  target' := by rw [fundamentalAngleCycle_one, sub_self]
  continuous_toFun := by
    refine (continuous_argAngle_sub (γ.continuous.comp fundamentalAngleCycle.continuous)
      continuous_const ?_).sub continuous_const
    intro t h
    exact hz ⟨fundamentalAngleCycle t, h⟩

/-- Integer topological winding number `wind(γ, z) ∈ ℤ` of `γ : PlanarLoop` around `z : ℂ`
(defined to be `0` if `z ∈ loopTrace γ`). -/
def loopWindingNumber (γ : PlanarLoop) (z : ℂ) : ℤ :=
  @dite _ (z ∉ loopTrace γ) (Classical.propDecidable _)
    (fun hz ↦
      @AddCircle.windingNumber (2 * Real.pi) instFactTwoMulPiPos 0
        (.of (.mk (normAngleLoop γ z hz))))
    (fun _ ↦ 0)

/-- Evaluation of `loopWindingNumber` off `loopTrace γ`. -/
lemma loopWindingNumber_eq_of_notMem {γ : PlanarLoop} {z : ℂ} (hz : z ∉ loopTrace γ) :
    loopWindingNumber γ z =
      @AddCircle.windingNumber (2 * Real.pi) instFactTwoMulPiPos 0
        (.of (.mk (normAngleLoop γ z hz))) := by
  classical
  simp [loopWindingNumber, hz]

/-- On `loopTrace γ`, `loopWindingNumber γ z` takes the convention value `0`. -/
lemma loopWindingNumber_eq_zero_of_mem_loopTrace {γ : PlanarLoop} {z : ℂ} (hz : z ∈ loopTrace γ) :
    loopWindingNumber γ z = 0 := by
  classical
  simp [loopWindingNumber, hz]

/-- Surrounded interior `inside(γ) = {z ∉ trace(γ) | |wind(γ, z)| = 1}`. -/
def loopInside (γ : PlanarLoop) : Set ℂ :=
  {z : ℂ | z ∉ loopTrace γ ∧ |loopWindingNumber γ z| = 1}

/-- Definitional formula for `PlanarLoopGasket.loopInside`. -/
lemma loopInside_def (γ : PlanarLoop) :
    loopInside γ = {z : ℂ | z ∉ loopTrace γ ∧ |loopWindingNumber γ z| = 1} := by rfl

/-- Membership characterization for `PlanarLoopGasket.loopInside`. -/
@[simp, grind =]
lemma mem_loopInside_iff {γ : PlanarLoop} {z : ℂ} :
    z ∈ loopInside γ ↔ z ∉ loopTrace γ ∧ |loopWindingNumber γ z| = 1 := by rfl

/-- Positively surrounded region `{z ∉ trace(γ) | wind(γ, z) = 1}`. -/
def loopSurroundsPos (γ : PlanarLoop) : Set ℂ :=
  {z : ℂ | z ∉ loopTrace γ ∧ loopWindingNumber γ z = 1}

/-- Definitional formula for `PlanarLoopGasket.loopSurroundsPos`. -/
lemma loopSurroundsPos_def (γ : PlanarLoop) :
    loopSurroundsPos γ = {z : ℂ | z ∉ loopTrace γ ∧ loopWindingNumber γ z = 1} := by rfl

/-- Unwound exterior `outside(γ) = {z ∉ trace(γ) | wind(γ, z) = 0}`. -/
def loopOutside (γ : PlanarLoop) : Set ℂ :=
  {z : ℂ | z ∉ loopTrace γ ∧ loopWindingNumber γ z = 0}

/-- Definitional formula for `PlanarLoopGasket.loopOutside`. -/
lemma loopOutside_def (γ : PlanarLoop) :
    loopOutside γ = {z : ℂ | z ∉ loopTrace γ ∧ loopWindingNumber γ z = 0} := by rfl

/-- Membership characterization for `PlanarLoopGasket.loopOutside`. -/
@[simp, grind =]
lemma mem_loopOutside_iff {γ : PlanarLoop} {z : ℂ} :
    z ∈ loopOutside γ ↔ z ∉ loopTrace γ ∧ loopWindingNumber γ z = 0 := by rfl

/-- `loopInside γ` and `loopOutside γ` are disjoint. -/
lemma disjoint_loopInside_loopOutside (γ : PlanarLoop) :
    Disjoint (loopInside γ) (loopOutside γ) := by
  refine Set.disjoint_left.mpr fun z hin hout ↦ ?_
  have h1 := hin.2
  rw [hout.2] at h1
  norm_num at h1

/-- **Path-invariance of `loopWindingNumber` off `loopTrace γ`.** Any continuous path `η` in `ℂ`
avoiding `loopTrace γ` preserves `loopWindingNumber γ`. -/
theorem loopWindingNumber_eq_of_path_disjoint (γ : PlanarLoop) {z₁ z₂ : ℂ} (η : Path z₁ z₂)
    (hη : ∀ s : unitInterval, η s ∉ loopTrace γ) :
    loopWindingNumber γ z₁ = loopWindingNumber γ z₂ := by
  have hz₁ : z₁ ∉ loopTrace γ := by simpa using hη 0
  have hz₂ : z₂ ∉ loopTrace γ := by simpa using hη 1
  rw [loopWindingNumber_eq_of_notMem hz₁, loopWindingNumber_eq_of_notMem hz₂]
  have hhom : Path.Homotopic (normAngleLoop γ z₁ hz₁) (normAngleLoop γ z₂ hz₂) := by
    refine ⟨{
      toFun := fun p ↦ (Complex.arg (γ (fundamentalAngleCycle p.2) - η p.1) : Real.Angle) -
        (Complex.arg (γ 0 - η p.1) : Real.Angle)
      continuous_toFun := by
        refine (continuous_argAngle_sub (γ.continuous.comp
          (fundamentalAngleCycle.continuous.comp continuous_snd))
          (η.continuous.comp continuous_fst) ?_).sub
          (continuous_argAngle_sub continuous_const (η.continuous.comp continuous_fst) ?_)
        · intro p hp
          exact hη p.1 ⟨fundamentalAngleCycle p.2, hp⟩
        · intro p hp
          exact hη p.1 ⟨0, hp⟩
      map_zero_left := fun t ↦ by simp [normAngleLoop]
      map_one_left := fun t ↦ by simp [normAngleLoop]
      prop' := by
        intro s t ht
        rcases ht with rfl | rfl
        · simp [normAngleLoop]
        · simp [normAngleLoop] }⟩
  have hq : Path.Homotopic.Quotient.mk (normAngleLoop γ z₁ hz₁) =
      Path.Homotopic.Quotient.mk (normAngleLoop γ z₂ hz₂) :=
    Path.Homotopic.Quotient.eq.mpr hhom
  exact congrArg
    (fun q ↦ @AddCircle.windingNumber (2 * Real.pi) instFactTwoMulPiPos 0 (.of q)) hq

/-- **Slit-plane vanishing criterion**: if `γ θ - z ∈ Complex.slitPlane` for every `θ : Real.Angle`,
then `loopWindingNumber γ z = 0`. -/
theorem loopWindingNumber_eq_zero_of_slitPlane {γ : PlanarLoop} {z : ℂ}
    (hslit : ∀ θ : Real.Angle, γ θ - z ∈ Complex.slitPlane) :
    loopWindingNumber γ z = 0 := by
  have hz : z ∉ loopTrace γ := by
    rintro ⟨θ, rfl⟩
    exact Complex.slitPlane_ne_zero (hslit θ) (sub_self (γ θ))
  rw [loopWindingNumber_eq_of_notMem hz]
  let f : C(unitInterval, ℝ) :=
    { toFun := fun t ↦ Complex.arg (γ (fundamentalAngleCycle t) - z) - Complex.arg (γ 0 - z)
      continuous_toFun := by
        rw [continuous_iff_continuousAt]
        intro t
        have hsub : Continuous (fun s : unitInterval ↦ γ (fundamentalAngleCycle s) - z) :=
          (γ.continuous.comp fundamentalAngleCycle.continuous).sub continuous_const
        exact (Filter.Tendsto.comp (Complex.continuousAt_arg (hslit (fundamentalAngleCycle t)))
          (hsub.tendsto t)).sub continuousAt_const }
  have hf_lift : ((↑) : ℝ → Real.Angle) ∘ f = normAngleLoop γ z hz := by
    ext t
    simp [f, normAngleLoop]
  have hdiv := @AddCircle.windingNumber_eq_div (2 * Real.pi) instFactTwoMulPiPos 0
    (normAngleLoop γ z hz) f hf_lift
  have hf10 : f 1 - f 0 = 0 := by
    simp [f]
  rw [hf10, zero_div] at hdiv
  exact_mod_cast hdiv

/-- Standard positively oriented unit circle loop `θ ↦ exp(i θ)` in `ℂ`. -/
def unitCircleLoop : PlanarLoop :=
  ⟨fun θ ↦ (AddCircle.homeomorphCircle' θ : ℂ),
    continuous_subtype_val.comp AddCircle.homeomorphCircle'.continuous⟩

/-- Norm of every point on `unitCircleLoop` equals `1`. -/
@[simp, grind =]
lemma norm_unitCircleLoop (θ : Real.Angle) : ‖unitCircleLoop θ‖ = 1 :=
  (AddCircle.homeomorphCircle' θ).norm_coe

/-- Membership in `loopTrace unitCircleLoop` implies unit norm. -/
lemma norm_eq_one_of_mem_loopTrace_unitCircleLoop {z : ℂ} (hz : z ∈ loopTrace unitCircleLoop) :
    ‖z‖ = 1 := by
  obtain ⟨θ, rfl⟩ := hz
  exact norm_unitCircleLoop θ

/-- `unitCircleLoop` winds around `0 : ℂ` with degree `+1`. -/
@[simp, grind =]
theorem loopWindingNumber_unitCircleLoop_zero : loopWindingNumber unitCircleLoop 0 = 1 := by
  have hz0 : (0 : ℂ) ∉ loopTrace unitCircleLoop := fun h ↦ by
    have hn := norm_eq_one_of_mem_loopTrace_unitCircleLoop h
    simp at hn
  rw [loopWindingNumber_eq_of_notMem hz0]
  have hp : normAngleLoop unitCircleLoop 0 hz0 = AddCircle.zsmulLoop (2 * Real.pi) 0 1 := by
    ext t
    have harg : ∀ θ : Real.Angle, (Complex.arg (unitCircleLoop θ - 0) : Real.Angle) = θ := by
      intro θ
      simp [unitCircleLoop]
    change (Complex.arg (unitCircleLoop (fundamentalAngleCycle t) - 0) : Real.Angle) -
      (Complex.arg (unitCircleLoop 0 - 0) : Real.Angle) =
        (AddCircle.zsmulLoop (2 * Real.pi) 0 1) t
    rw [harg, harg, sub_zero]
    rfl
  rw [hp]
  simpa using AddCircle.windingNumber_zsmulLoop (p := 2 * Real.pi) 0 1

/-- Every point `z : ℂ` strictly inside the unit disk (`‖z‖ < 1`) has
`loopWindingNumber unitCircleLoop z = 1` and lies in `loopInside unitCircleLoop`. -/
theorem loopWindingNumber_unitCircleLoop_of_norm_lt {z : ℂ} (hz : ‖z‖ < 1) :
    loopWindingNumber unitCircleLoop z = 1 := by
  let η : Path (0 : ℂ) z :=
    { toFun := fun s ↦ (s : ℝ) • z
      source' := by simp
      target' := by simp
      continuous_toFun := continuous_subtype_val.smul continuous_const }
  have hη : ∀ s : unitInterval, η s ∉ loopTrace unitCircleLoop := by
    intro s hs
    have h1 : ‖(s : ℝ) • z‖ = 1 := norm_eq_one_of_mem_loopTrace_unitCircleLoop hs
    have hlt : ‖(s : ℝ) • z‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg s.2.1]
      rcases eq_or_lt_of_le s.2.2 with hs1 | hs1
      · rw [hs1, one_mul]; exact hz
      · exact (mul_le_of_le_one_right s.2.1 hz.le).trans_lt hs1
    linarith
  rw [← loopWindingNumber_eq_of_path_disjoint unitCircleLoop η hη]
  exact loopWindingNumber_unitCircleLoop_zero

/-- Every `z : ℂ` with `z.re < -1` has `loopWindingNumber unitCircleLoop z = 0` and lies in
`loopOutside unitCircleLoop`. -/
theorem loopWindingNumber_unitCircleLoop_of_re_lt_neg_one {z : ℂ} (hz : z.re < -1) :
    loopWindingNumber unitCircleLoop z = 0 := by
  refine loopWindingNumber_eq_zero_of_slitPlane fun θ ↦ Or.inl ?_
  have hre : -1 ≤ (unitCircleLoop θ).re := by
    have habs := Complex.abs_re_le_norm (unitCircleLoop θ)
    rw [norm_unitCircleLoop] at habs
    exact neg_le_of_abs_le habs
  simp only [Complex.sub_re]
  linarith

/-- Concrete non-degeneracy witness: `loopEnsembleHausdorffDist ∅ {unitCircleLoop} = 1`. -/
theorem loopEnsembleHausdorffDist_empty_unitCircleLoop :
    loopEnsembleHausdorffDist ∅ {unitCircleLoop} = 1 :=
  loopEnsembleHausdorffDist_empty_of_nonempty (singleton_nonempty unitCircleLoop)

/-- Non-degeneracy of bounded `loopEnsembleHausdorffDist`-Lipschitz test functionals: the indicator
of nonemptiness is bounded by `1`, `1`-Lipschitz for `loopEnsembleHausdorffDist`, and separates `∅`
from `{unitCircleLoop}`. -/
theorem exists_nonconstant_lipschitz_loopEnsembleHausdorffDist :
    ∃ F : Set PlanarLoop → ℝ,
      (∀ G : Set PlanarLoop, |F G| ≤ 1) ∧
      (∀ G₁ G₂ : Set PlanarLoop, |F G₁ - F G₂| ≤ loopEnsembleHausdorffDist G₁ G₂) ∧
      F ∅ ≠ F {unitCircleLoop} := by
  classical
  refine ⟨fun G ↦ if G = ∅ then 0 else 1, fun G ↦ ?_, fun G₁ G₂ ↦ ?_, ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · by_cases h1 : G₁ = ∅ <;> by_cases h2 : G₂ = ∅
    · simp [h1, h2]
    · have hne : G₂.Nonempty := Set.nonempty_iff_ne_empty.mpr h2
      simp [h1, h2, loopEnsembleHausdorffDist_empty_of_nonempty hne]
    · have hne : G₁.Nonempty := Set.nonempty_iff_ne_empty.mpr h1
      simp [h1, h2, loopEnsembleHausdorffDist_nonempty_empty hne]
    · simp [h1, h2, loopEnsembleHausdorffDist_nonneg]
  · simp

end WindingNumber

/-! ### Section 3: Admissible Loop Paths, Prime-End Completion, and Gasket Clusters -/

section PrimeEndsAndClusters

/-- Off-loop set `U_off(G) = {z ∈ U | ∀ γ ∈ G, z ∉ loopTrace γ}`. -/
def offLoopSet (U : Set ℂ) (G : Set PlanarLoop) : Set ℂ :=
  {z ∈ U | ∀ γ ∈ G, z ∉ loopTrace γ}

/-- Definitional formula for `PlanarLoopGasket.offLoopSet`. -/
lemma offLoopSet_def (U : Set ℂ) (G : Set PlanarLoop) :
    offLoopSet U G = {z ∈ U | ∀ γ ∈ G, z ∉ loopTrace γ} := by rfl

/-- Membership characterization for `PlanarLoopGasket.offLoopSet`. -/
@[simp, grind =]
lemma mem_offLoopSet_iff {U : Set ℂ} {G : Set PlanarLoop} {z : ℂ} :
    z ∈ offLoopSet U G ↔ z ∈ U ∧ ∀ γ ∈ G, z ∉ loopTrace γ := by rfl

/-- Subtype of points in `U` avoiding all loops in `G`. -/
abbrev OffLoopPoint (U : Set ℂ) (G : Set PlanarLoop) : Type := ↥(offLoopSet U G)

/-- A continuous path `η : Path x y` is `(U, G)`-admissible if it stays inside `U` and does not
cross any loop `γ ∈ G` (its off-trace points maintain constant `loopWindingNumber γ`). -/
def IsAdmissibleLoopPath (U : Set ℂ) (G : Set PlanarLoop) (x y : ℂ) (η : Path x y) : Prop :=
  (∀ t : unitInterval, η t ∈ U) ∧
    ∀ γ ∈ G, ∀ s t : unitInterval,
      η s ∉ loopTrace γ → η t ∉ loopTrace γ → loopWindingNumber γ (η s) = loopWindingNumber γ (η t)

/-- Definitional formula for `PlanarLoopGasket.IsAdmissibleLoopPath`. -/
lemma isAdmissibleLoopPath_def (U : Set ℂ) (G : Set PlanarLoop) (x y : ℂ) (η : Path x y) :
    IsAdmissibleLoopPath U G x y η =
      ((∀ t : unitInterval, η t ∈ U) ∧
        ∀ γ ∈ G, ∀ s t : unitInterval, η s ∉ loopTrace γ → η t ∉ loopTrace γ →
          loopWindingNumber γ (η s) = loopWindingNumber γ (η t)) := by
  rfl

/-- Constant path at `x ∈ U` is `(U, G)`-admissible. -/
lemma isAdmissibleLoopPath_refl {U : Set ℂ} (G : Set PlanarLoop) {x : ℂ} (hx : x ∈ U) :
    IsAdmissibleLoopPath U G x x (Path.refl x) :=
  ⟨fun _ ↦ hx, fun _ _ _ _ _ _ ↦ rfl⟩

/-- Reversing an admissible path yields an admissible path. -/
lemma IsAdmissibleLoopPath.symm {U : Set ℂ} {G : Set PlanarLoop} {x y : ℂ} {η : Path x y}
    (hη : IsAdmissibleLoopPath U G x y η) :
    IsAdmissibleLoopPath U G y x η.symm :=
  ⟨fun t ↦ hη.1 (σ t), fun γ hγ s t hs ht ↦ hη.2 γ hγ (σ s) (σ t) hs ht⟩

/-- Concatenation of two admissible paths meeting at an off-loop midpoint `y ∈ offLoopSet U G` is
admissible. -/
lemma IsAdmissibleLoopPath.trans_of_mem_offLoopSet {U : Set ℂ} {G : Set PlanarLoop} {x y z : ℂ}
    (hy : y ∈ offLoopSet U G) {η₁ : Path x y} {η₂ : Path y z}
    (h₁ : IsAdmissibleLoopPath U G x y η₁) (h₂ : IsAdmissibleLoopPath U G y z η₂) :
    IsAdmissibleLoopPath U G x z (η₁.trans η₂) := by
  refine ⟨fun t ↦ ?_, fun γ hγ s t hs ht ↦ ?_⟩
  · have hmem : (η₁.trans η₂) t ∈ range (η₁.trans η₂) := mem_range_self t
    rw [Path.trans_range] at hmem
    rcases hmem with ⟨u, hu⟩ | ⟨u, hu⟩
    · rw [← hu]; exact h₁.1 u
    · rw [← hu]; exact h₂.1 u
  · have hyγ : y ∉ loopTrace γ := hy.2 γ hγ
    have heq : ∀ r : unitInterval, (η₁.trans η₂) r ∉ loopTrace γ →
        loopWindingNumber γ ((η₁.trans η₂) r) = loopWindingNumber γ y := by
      intro r hr
      have hmem : (η₁.trans η₂) r ∈ range (η₁.trans η₂) := mem_range_self r
      rw [Path.trans_range] at hmem
      rcases hmem with ⟨u, hu⟩ | ⟨u, hu⟩
      · rw [← hu] at hr ⊢
        simpa using h₁.2 γ hγ u 1 hr (by simpa using hyγ)
      · rw [← hu] at hr ⊢
        have h0u := (h₂.2 γ hγ 0 u (by simpa using hyγ) hr).symm
        simpa using h0u
    exact (heq s hs).trans (heq t ht).symm

/-- Extended path distance `d^pt_{U, G}(x, y) = ⨅ η, ediam(range η) ∈ ℝ≥0∞` over `(U, G)`-admissible
paths from `x` to `y`. -/
def loopPathEDist (U : Set ℂ) (G : Set PlanarLoop) (x y : ℂ) : ℝ≥0∞ :=
  ⨅ (η : Path x y) (_ : IsAdmissibleLoopPath U G x y η), Metric.ediam (range η)

/-- Definitional formula for `PlanarLoopGasket.loopPathEDist`. -/
lemma loopPathEDist_def (U : Set ℂ) (G : Set PlanarLoop) (x y : ℂ) :
    loopPathEDist U G x y =
      ⨅ (η : Path x y) (_ : IsAdmissibleLoopPath U G x y η), Metric.ediam (range η) := by
  rfl

/-- `loopPathEDist U G x x = 0` for every `x ∈ U`. -/
@[simp, grind =]
lemma loopPathEDist_self {U : Set ℂ} (G : Set PlanarLoop) {x : ℂ} (hx : x ∈ U) :
    loopPathEDist U G x x = 0 := by
  refine le_antisymm ?_ bot_le
  refine iInf₂_le_of_le (Path.refl x) (isAdmissibleLoopPath_refl G hx) ?_
  simp

/-- Symmetry of `loopPathEDist`. -/
lemma loopPathEDist_symm (U : Set ℂ) (G : Set PlanarLoop) (x y : ℂ) :
    loopPathEDist U G x y = loopPathEDist U G y x := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun η hη ↦ iInf₂_le_of_le η.symm hη.symm ?_
    rw [Path.symm_range]
  · refine le_iInf₂ fun η hη ↦ iInf₂_le_of_le η.symm hη.symm ?_
    rw [Path.symm_range]

/-- Euclidean extended distance is bounded above by `loopPathEDist`. -/
lemma edist_le_loopPathEDist (U : Set ℂ) (G : Set PlanarLoop) (x y : ℂ) :
    edist x y ≤ loopPathEDist U G x y := by
  refine le_iInf₂ fun η _ ↦ ?_
  have hx : x ∈ range η := ⟨0, η.source⟩
  have hy : y ∈ range η := ⟨1, η.target⟩
  exact Metric.edist_le_ediam_of_mem hx hy

/-- Triangle inequality for `loopPathEDist` across any off-loop midpoint `y ∈ offLoopSet U G`. -/
theorem loopPathEDist_triangle {U : Set ℂ} {G : Set PlanarLoop} {x y z : ℂ}
    (hy : y ∈ offLoopSet U G) :
    loopPathEDist U G x z ≤ loopPathEDist U G x y + loopPathEDist U G y z := by
  by_cases hxy : loopPathEDist U G x y = ⊤
  · simp [hxy]
  by_cases hyz : loopPathEDist U G y z = ⊤
  · simp [hyz]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε2 : (0 : ℝ≥0∞) < ENNReal.ofReal ((ε : ℝ) / 2) :=
    ENNReal.ofReal_pos.mpr (half_pos (NNReal.coe_pos.mpr hε))
  have hlt1 : loopPathEDist U G x y < loopPathEDist U G x y + ENNReal.ofReal ((ε : ℝ) / 2) :=
    ENNReal.lt_add_right hxy hε2.ne'
  have hlt2 : loopPathEDist U G y z < loopPathEDist U G y z + ENNReal.ofReal ((ε : ℝ) / 2) :=
    ENNReal.lt_add_right hyz hε2.ne'
  rw [loopPathEDist_def] at hlt1 hlt2
  simp only [iInf_lt_iff] at hlt1 hlt2
  obtain ⟨η₁, hη₁, hd₁⟩ := hlt1
  obtain ⟨η₂, hη₂, hd₂⟩ := hlt2
  refine (iInf₂_le (η₁.trans η₂) (hη₁.trans_of_mem_offLoopSet hy hη₂)).trans ?_
  have hunion : Metric.ediam (range (η₁.trans η₂)) ≤
      Metric.ediam (range η₁) + Metric.ediam (range η₂) := by
    rw [Path.trans_range]
    exact Metric.ediam_union_le ⟨y, ⟨1, η₁.target⟩, ⟨0, η₂.source⟩⟩
  have hsum_eps : ENNReal.ofReal ((ε : ℝ) / 2) + ENNReal.ofReal ((ε : ℝ) / 2) = (ε : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves, ENNReal.ofReal_coe_nnreal]
  calc Metric.ediam (range (η₁.trans η₂))
      ≤ Metric.ediam (range η₁) + Metric.ediam (range η₂) := hunion
    _ ≤ (loopPathEDist U G x y + ENNReal.ofReal ((ε : ℝ) / 2)) +
          (loopPathEDist U G y z + ENNReal.ofReal ((ε : ℝ) / 2)) := add_le_add hd₁.le hd₂.le
    _ = loopPathEDist U G x y + loopPathEDist U G y z +
          (ENNReal.ofReal ((ε : ℝ) / 2) + ENNReal.ofReal ((ε : ℝ) / 2)) := by ac_rfl
    _ = loopPathEDist U G x y + loopPathEDist U G y z + ε := by rw [hsum_eps]

/-- If `x` and `y` are off-trace for `γ ∈ G` and have distinct winding numbers around `γ`, then no
`(U, G)`-admissible path connects `x` to `y`, so `loopPathEDist U G x y = ⊤`. -/
lemma loopPathEDist_eq_top_of_loopWindingNumber_ne {U : Set ℂ} {G : Set PlanarLoop} {γ : PlanarLoop}
    (hγ : γ ∈ G) {x y : ℂ} (hx : x ∉ loopTrace γ) (hy : y ∉ loopTrace γ)
    (hne : loopWindingNumber γ x ≠ loopWindingNumber γ y) :
    loopPathEDist U G x y = ⊤ := by
  rw [loopPathEDist_def, iInf_eq_top]
  intro η
  rw [iInf_eq_top]
  intro hη
  exfalso
  have heq := hη.2 γ hγ 0 1 (by simpa using hx) (by simpa using hy)
  simp only [Path.source, Path.target] at heq
  exact hne heq

/-- Cluster-separating distance cap `K_U = diam(U) + 1 ≥ 1`. -/
def offLoopDistCap (U : Set ℂ) : ℝ := Metric.diam U + 1

private lemma one_le_offLoopDistCap (U : Set ℂ) : 1 ≤ offLoopDistCap U := by
  dsimp only [offLoopDistCap]
  linarith [Metric.diam_nonneg (s := U)]

private lemma offLoopDistCap_pos (U : Set ℂ) : 0 < offLoopDistCap U :=
  lt_of_lt_of_le zero_lt_one (one_le_offLoopDistCap U)

/-- Real path metric on `OffLoopPoint U G`: coincides with `(loopPathEDist U G x y).toReal` on every
admissible-path cluster of a bounded domain `U` and separates distinct clusters by `diam(U) + 1`. -/
def offLoopDist (U : Set ℂ) (G : Set PlanarLoop) (x y : OffLoopPoint U G) : ℝ :=
  (min (loopPathEDist U G x.1 y.1) (ENNReal.ofReal (offLoopDistCap U))).toReal

private lemma min_edist_cap_triangle {a b c K : ℝ≥0∞} (h : a ≤ b + c) :
    min a K ≤ min b K + min c K := by
  rcases le_total K b with hb | hb
  · exact (min_le_right a K).trans ((le_of_eq (min_eq_right hb).symm).trans le_self_add)
  rcases le_total K c with hc | hc
  · exact (min_le_right a K).trans ((le_of_eq (min_eq_right hc).symm).trans le_add_self)
  rw [min_eq_left hb, min_eq_left hc]
  exact (min_le_left a K).trans h

private lemma min_dist_one_le_offLoopDist {U : Set ℂ} {G : Set PlanarLoop}
    (x y : OffLoopPoint U G) :
    min (dist x.1 y.1) 1 ≤ offLoopDist U G x y := by
  have h1 : ENNReal.ofReal (min (dist x.1 y.1) 1) ≤
      min (loopPathEDist U G x.1 y.1) (ENNReal.ofReal (offLoopDistCap U)) := by
    refine le_min ?_ ?_
    · calc ENNReal.ofReal (min (dist x.1 y.1) 1)
          ≤ ENNReal.ofReal (dist x.1 y.1) := ENNReal.ofReal_le_ofReal (min_le_left _ _)
        _ = edist x.1 y.1 := (edist_dist x.1 y.1).symm
        _ ≤ loopPathEDist U G x.1 y.1 := edist_le_loopPathEDist U G x.1 y.1
    · exact ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans (one_le_offLoopDistCap U))
  have hfin : min (loopPathEDist U G x.1 y.1) (ENNReal.ofReal (offLoopDistCap U)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
  have htr := ENNReal.toReal_mono hfin h1
  rwa [ENNReal.toReal_ofReal (le_min dist_nonneg _root_.zero_le_one)] at htr

/-- Wrapper carrier equipping `OffLoopPoint U G` with the non-crossing path metric. -/
structure LoopMetricOffPoint (U : Set ℂ) (G : Set PlanarLoop) where
  /-- Underlying off-loop point in `U`. -/
  point : OffLoopPoint U G

instance instMetricSpaceLoopMetricOffPoint (U : Set ℂ) (G : Set PlanarLoop) :
    MetricSpace (LoopMetricOffPoint U G) where
  dist x y := offLoopDist U G x.point y.point
  dist_self x := by simp [offLoopDist, loopPathEDist_self G x.point.2.1]
  dist_comm x y := by simp [offLoopDist, loopPathEDist_symm]
  dist_triangle x y z := by
    let K := ENNReal.ofReal (offLoopDistCap U)
    have htri : min (loopPathEDist U G x.point.1 z.point.1) K ≤
        min (loopPathEDist U G x.point.1 y.point.1) K +
          min (loopPathEDist U G y.point.1 z.point.1) K :=
      min_edist_cap_triangle (loopPathEDist_triangle y.point.2)
    have hf1 : min (loopPathEDist U G x.point.1 y.point.1) K ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
    have hf2 : min (loopPathEDist U G y.point.1 z.point.1) K ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
    have hadd : (min (loopPathEDist U G x.point.1 y.point.1) K +
        min (loopPathEDist U G y.point.1 z.point.1) K).toReal =
          offLoopDist U G x.point y.point + offLoopDist U G y.point z.point :=
      ENNReal.toReal_add hf1 hf2
    change (min (loopPathEDist U G x.point.1 z.point.1) K).toReal ≤
      offLoopDist U G x.point y.point + offLoopDist U G y.point z.point
    rw [← hadd]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩) htri
  eq_of_dist_eq_zero {x y} h0 := by
    have hmin := (min_dist_one_le_offLoopDist x.point y.point).trans_eq h0
    have hd0 : dist x.point.1 y.point.1 ≤ 0 := by
      rcases min_cases (dist x.point.1 y.point.1) 1 with ⟨h, _⟩ | ⟨h, _⟩
      · linarith
      · linarith
    cases x; cases y
    congr
    exact Subtype.ext (dist_le_zero.mp hd0)

/-- Distance formula on `LoopMetricOffPoint U G`. -/
lemma dist_loopMetricOffPoint_eq (U : Set ℂ) (G : Set PlanarLoop)
    (x y : LoopMetricOffPoint U G) :
    dist x y = offLoopDist U G x.point y.point := by
  rfl

/-- On any bounded region `U ⊆ ℂ`, Euclidean distance is bounded above by the path metric on
`LoopMetricOffPoint U G`. -/
lemma dist_point_le_dist_of_isBounded {U : Set ℂ} (hU : Bornology.IsBounded U)
    (G : Set PlanarLoop) (x y : LoopMetricOffPoint U G) :
    dist x.point.1 y.point.1 ≤ dist x y := by
  rw [dist_loopMetricOffPoint_eq]
  have hd_cap : dist x.point.1 y.point.1 ≤ offLoopDistCap U := by
    have hdiam := Metric.dist_le_diam_of_mem hU x.point.2.1 y.point.2.1
    dsimp only [offLoopDistCap]
    linarith
  have hle : ENNReal.ofReal (dist x.point.1 y.point.1) ≤
      min (loopPathEDist U G x.point.1 y.point.1) (ENNReal.ofReal (offLoopDistCap U)) := by
    refine le_min ?_ (ENNReal.ofReal_le_ofReal hd_cap)
    rw [← edist_dist]
    exact edist_le_loopPathEDist U G x.point.1 y.point.1
  have hfin : min (loopPathEDist U G x.point.1 y.point.1)
      (ENNReal.ofReal (offLoopDistCap U)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
  have htr := ENNReal.toReal_mono hfin hle
  rwa [ENNReal.toReal_ofReal dist_nonneg] at htr

/-- Euclidean evaluation on `LoopMetricOffPoint U G` is `1`-Lipschitz whenever `U` is bounded. -/
lemma lipschitzWith_eval_loopMetricOffPoint {U : Set ℂ} (hU : Bornology.IsBounded U)
    (G : Set PlanarLoop) :
    LipschitzWith 1 (fun x : LoopMetricOffPoint U G ↦ x.point.1) :=
  LipschitzWith.mk_one fun x y ↦ dist_point_le_dist_of_isBounded hU G x y

/-- **Prime-end metric space `Λ(U, G)`**: metric completion of `LoopMetricOffPoint U G` with respect
to the non-crossing path metric. -/
abbrev PrimeEndSpace (U : Set ℂ) (G : Set PlanarLoop) : Type :=
  UniformSpace.Completion (LoopMetricOffPoint U G)

/-- Canonical Euclidean projection `π : PrimeEndSpace U G → ℂ` extending evaluation on
`LoopMetricOffPoint U G`. -/
def primeEndProj (U : Set ℂ) (G : Set PlanarLoop) : PrimeEndSpace U G → ℂ :=
  UniformSpace.Completion.extension (fun x : LoopMetricOffPoint U G ↦ x.point.1)

/-- Definitional formula for `PlanarLoopGasket.primeEndProj`. -/
lemma primeEndProj_def (U : Set ℂ) (G : Set PlanarLoop) :
    primeEndProj U G =
      UniformSpace.Completion.extension (fun x : LoopMetricOffPoint U G ↦ x.point.1) := by
  rfl

/-- On bounded `U`, `primeEndProj U G` agrees with the underlying Euclidean coordinate on embedded
off-loop points. -/
@[simp, grind =]
lemma primeEndProj_coe {U : Set ℂ} (hU : Bornology.IsBounded U) (G : Set PlanarLoop)
    (x : LoopMetricOffPoint U G) :
    primeEndProj U G (x : PrimeEndSpace U G) = x.point.1 :=
  UniformSpace.Completion.extension_coe
    (lipschitzWith_eval_loopMetricOffPoint hU G).uniformContinuous x

/-- **1-Lipschitz continuity of `primeEndProj` on `PrimeEndSpace U G`** for bounded `U`. -/
theorem lipschitzWith_primeEndProj {U : Set ℂ} (hU : Bornology.IsBounded U)
    (G : Set PlanarLoop) :
    LipschitzWith 1 (primeEndProj U G) := by
  refine LipschitzWith.mk_one fun p q ↦ ?_
  induction p, q using UniformSpace.Completion.induction_on₂ with
  | hp =>
    exact isClosed_le ((UniformSpace.Completion.continuous_extension.comp continuous_fst).dist
      (UniformSpace.Completion.continuous_extension.comp continuous_snd))
      (continuous_fst.dist continuous_snd)
  | ih x y =>
    rw [primeEndProj_coe hU G x, primeEndProj_coe hU G y, UniformSpace.Completion.dist_eq]
    exact dist_point_le_dist_of_isBounded hU G x y

/-- Equivalence relation on `LoopMetricOffPoint U G` identifying points joined by a
`(U, G)`-admissible path. -/
def SameLoopCluster (U : Set ℂ) (G : Set PlanarLoop) (x y : LoopMetricOffPoint U G) : Prop :=
  ∃ η : Path x.point.1 y.point.1, IsAdmissibleLoopPath U G x.point.1 y.point.1 η

/-- `SameLoopCluster U G` is an equivalence relation. -/
theorem equivalence_sameLoopCluster (U : Set ℂ) (G : Set PlanarLoop) :
    Equivalence (SameLoopCluster U G) where
  refl x := ⟨Path.refl x.point.1, isAdmissibleLoopPath_refl G x.point.2.1⟩
  symm := fun ⟨η, hη⟩ ↦ ⟨η.symm, hη.symm⟩
  trans := fun {_ y _} ⟨η₁, h₁⟩ ⟨η₂, h₂⟩ ↦
    ⟨η₁.trans η₂, h₁.trans_of_mem_offLoopSet y.point.2 h₂⟩

/-- Collection of prime-end gasket clusters of `(U, G)`: closures in `PrimeEndSpace U G` of the
`SameLoopCluster` equivalence classes. -/
def gasketClusters (U : Set ℂ) (G : Set PlanarLoop) : Set (Set (PrimeEndSpace U G)) :=
  {K | ∃ x : LoopMetricOffPoint U G,
    K = closure (((↑) : LoopMetricOffPoint U G → PrimeEndSpace U G) ''
      {y | SameLoopCluster U G x y})}

/-- Definitional formula for `PlanarLoopGasket.gasketClusters`. -/
lemma gasketClusters_def (U : Set ℂ) (G : Set PlanarLoop) :
    gasketClusters U G =
      {K | ∃ x : LoopMetricOffPoint U G,
        K = closure (((↑) : LoopMetricOffPoint U G → PrimeEndSpace U G) ''
          {y | SameLoopCluster U G x y})} := by
  rfl

/-- **Boundary-splitting prime-end witness**: on `U = ball 0 3` with `G = {unitCircleLoop}`, there
exist two distinct prime ends `p_in ≠ p_out` in `PrimeEndSpace U G` both projecting under
`primeEndProj U G` to the boundary point `-1 ∈ loopTrace unitCircleLoop`. -/
theorem exists_distinct_primeEnds_same_proj_unitCircleLoop :
    let U : Set ℂ := Metric.ball (0 : ℂ) 3
    let G : Set PlanarLoop := {unitCircleLoop}
    ∃ p_in p_out : PrimeEndSpace U G,
      p_in ≠ p_out ∧ primeEndProj U G p_in = -1 ∧ primeEndProj U G p_out = -1 := by
  intro U G
  have hU_bdd : Bornology.IsBounded U := Metric.isBounded_ball
  let xSeq : ℕ → LoopMetricOffPoint U G := fun k ↦
    ⟨⟨((-1 : ℝ) + 1 / ((k : ℝ) + 2) : ℝ), by
      have hk1 : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      have hk2 : 1 / ((k : ℝ) + 2) ≤ (1 / 2 : ℝ) :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
      have hnorm : ‖(((-1 : ℝ) + 1 / ((k : ℝ) + 2) : ℝ) : ℂ)‖ < 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
        constructor <;> linarith
      refine ⟨by simpa [U, mem_ball, dist_zero_right] using hnorm.trans (by norm_num), ?_⟩
      intro γ hγ hmem
      rw [mem_singleton_iff.mp hγ] at hmem
      exact hnorm.ne (norm_eq_one_of_mem_loopTrace_unitCircleLoop hmem)⟩⟩
  let ySeq : ℕ → LoopMetricOffPoint U G := fun k ↦
    ⟨⟨((-1 : ℝ) - 1 / ((k : ℝ) + 2) : ℝ), by
      have hk1 : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      have hk2 : 1 / ((k : ℝ) + 2) ≤ (1 / 2 : ℝ) :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
      have hnorm3 : ‖(((-1 : ℝ) - 1 / ((k : ℝ) + 2) : ℝ) : ℂ)‖ < 3 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
        constructor <;> linarith
      have hnorm1 : 1 < ‖(((-1 : ℝ) - 1 / ((k : ℝ) + 2) : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, lt_abs]
        exact Or.inr (by linarith)
      refine ⟨by simpa [U, mem_ball, dist_zero_right] using hnorm3, ?_⟩
      intro γ hγ hmem
      rw [mem_singleton_iff.mp hγ] at hmem
      exact hnorm1.ne' (norm_eq_one_of_mem_loopTrace_unitCircleLoop hmem)⟩⟩
  have hdist_seg : ∀ (a b : ℝ), |a| < 1 → |b| < 1 →
      ∀ (p q : LoopMetricOffPoint U G), p.point.1 = (a : ℂ) → q.point.1 = (b : ℂ) →
        dist p q ≤ |a - b| := by
    intro a b ha hb p q hp hq
    let seg : Path p.point.1 q.point.1 :=
      { toFun := fun t ↦ (((1 - (t : ℝ)) * a + (t : ℝ) * b : ℝ) : ℂ)
        source' := by simp [hp]
        target' := by simp [hq]
        continuous_toFun := Complex.continuous_ofReal.comp (by fun_prop) }
    have hseg_norm : ∀ t : unitInterval, ‖seg t‖ < 1 := by
      intro t
      change ‖(((1 - (t : ℝ)) * a + (t : ℝ) * b : ℝ) : ℂ)‖ < 1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
      rw [abs_lt] at ha hb
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
      have hmin : -1 < min a b := lt_min ha.1 hb.1
      have hmax : max a b < 1 := max_lt ha.2 hb.2
      have hlow : (1 - (t : ℝ)) * min a b + (t : ℝ) * min a b ≤
          (1 - (t : ℝ)) * a + (t : ℝ) * b :=
        add_le_add (mul_le_mul_of_nonneg_left (min_le_left a b) ht1)
          (mul_le_mul_of_nonneg_left (min_le_right a b) ht0)
      have hhigh : (1 - (t : ℝ)) * a + (t : ℝ) * b ≤
          (1 - (t : ℝ)) * max a b + (t : ℝ) * max a b :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left a b) ht1)
          (mul_le_mul_of_nonneg_left (le_max_right a b) ht0)
      constructor <;> linarith
    have hadm : IsAdmissibleLoopPath U G p.point.1 q.point.1 seg := by
      refine ⟨fun t ↦ ?_, fun γ hγ s t _ _ ↦ ?_⟩
      · have hlt3 : ‖seg t‖ < 3 := (hseg_norm t).trans (by norm_num)
        simpa [U, mem_ball, dist_zero_right] using hlt3
      · rw [mem_singleton_iff.mp hγ, loopWindingNumber_unitCircleLoop_of_norm_lt (hseg_norm s),
          loopWindingNumber_unitCircleLoop_of_norm_lt (hseg_norm t)]
    have hediam : Metric.ediam (range seg) ≤ ENNReal.ofReal |a - b| := by
      refine Metric.ediam_le fun z₁ hz₁ z₂ hz₂ ↦ ?_
      rcases hz₁ with ⟨t₁, rfl⟩
      rcases hz₂ with ⟨t₂, rfl⟩
      rw [edist_dist]
      refine ENNReal.ofReal_le_ofReal ?_
      have hdiff : seg t₁ - seg t₂ = (((t₁ : ℝ) - (t₂ : ℝ)) * (b - a) : ℝ) := by
        have hr : ((1 - (t₁ : ℝ)) * a + (t₁ : ℝ) * b) -
            ((1 - (t₂ : ℝ)) * a + (t₂ : ℝ) * b) = ((t₁ : ℝ) - (t₂ : ℝ)) * (b - a) := by ring
        change (((1 - (t₁ : ℝ)) * a + (t₁ : ℝ) * b : ℝ) : ℂ) -
          (((1 - (t₂ : ℝ)) * a + (t₂ : ℝ) * b : ℝ) : ℂ) = _
        rw [← Complex.ofReal_sub, hr]
      rw [dist_eq_norm, hdiff, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_sub_comm b a]
      have ht_le : |(t₁ : ℝ) - (t₂ : ℝ)| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [t₁.2.1, t₁.2.2, t₂.2.1, t₂.2.2]
      exact mul_le_of_le_one_left (abs_nonneg _) ht_le
    rw [dist_loopMetricOffPoint_eq, offLoopDist]
    have hle : min (loopPathEDist U G p.point.1 q.point.1) (ENNReal.ofReal (offLoopDistCap U)) ≤
        ENNReal.ofReal |a - b| :=
      (min_le_left _ _).trans ((iInf₂_le seg hadm).trans hediam)
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at htr
  have hdist_out : ∀ (a b : ℝ), -2 ≤ a → a < -1 → -2 ≤ b → b < -1 →
      ∀ (p q : LoopMetricOffPoint U G), p.point.1 = (a : ℂ) → q.point.1 = (b : ℂ) →
        dist p q ≤ |a - b| := by
    intro a b ha1 ha2 hb1 hb2 p q hp hq
    let seg : Path p.point.1 q.point.1 :=
      { toFun := fun t ↦ (((1 - (t : ℝ)) * a + (t : ℝ) * b : ℝ) : ℂ)
        source' := by simp [hp]
        target' := by simp [hq]
        continuous_toFun := Complex.continuous_ofReal.comp (by fun_prop) }
    have hseg_re : ∀ t : unitInterval, -2 ≤ (seg t).re ∧ (seg t).re < -1 := by
      intro t
      have hre_eq : (seg t).re = (1 - (t : ℝ)) * a + (t : ℝ) * b := Complex.ofReal_re _
      rw [hre_eq]
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
      have hmax : max a b < -1 := max_lt ha2 hb2
      have hlow : (1 - (t : ℝ)) * (-2) + (t : ℝ) * (-2) ≤
          (1 - (t : ℝ)) * a + (t : ℝ) * b :=
        add_le_add (mul_le_mul_of_nonneg_left ha1 ht1) (mul_le_mul_of_nonneg_left hb1 ht0)
      have hhigh : (1 - (t : ℝ)) * a + (t : ℝ) * b ≤
          (1 - (t : ℝ)) * max a b + (t : ℝ) * max a b :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left a b) ht1)
          (mul_le_mul_of_nonneg_left (le_max_right a b) ht0)
      constructor <;> linarith
    have hadm : IsAdmissibleLoopPath U G p.point.1 q.point.1 seg := by
      refine ⟨fun t ↦ ?_, fun γ hγ s t _ _ ↦ ?_⟩
      · have hnorm3 : ‖seg t‖ < 3 := by
          change ‖(((1 - (t : ℝ)) * a + (t : ℝ) * b : ℝ) : ℂ)‖ < 3
          rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
          have hbd := hseg_re t
          have hre_eq : (seg t).re = (1 - (t : ℝ)) * a + (t : ℝ) * b := Complex.ofReal_re _
          rw [hre_eq] at hbd
          constructor <;> linarith
        simpa [U, mem_ball, dist_zero_right] using hnorm3
      · rw [mem_singleton_iff.mp hγ,
          loopWindingNumber_unitCircleLoop_of_re_lt_neg_one (hseg_re s).2,
          loopWindingNumber_unitCircleLoop_of_re_lt_neg_one (hseg_re t).2]
    have hediam : Metric.ediam (range seg) ≤ ENNReal.ofReal |a - b| := by
      refine Metric.ediam_le fun z₁ hz₁ z₂ hz₂ ↦ ?_
      rcases hz₁ with ⟨t₁, rfl⟩
      rcases hz₂ with ⟨t₂, rfl⟩
      rw [edist_dist]
      refine ENNReal.ofReal_le_ofReal ?_
      have hdiff : seg t₁ - seg t₂ = (((t₁ : ℝ) - (t₂ : ℝ)) * (b - a) : ℝ) := by
        have hr : ((1 - (t₁ : ℝ)) * a + (t₁ : ℝ) * b) -
            ((1 - (t₂ : ℝ)) * a + (t₂ : ℝ) * b) = ((t₁ : ℝ) - (t₂ : ℝ)) * (b - a) := by ring
        change (((1 - (t₁ : ℝ)) * a + (t₁ : ℝ) * b : ℝ) : ℂ) -
          (((1 - (t₂ : ℝ)) * a + (t₂ : ℝ) * b : ℝ) : ℂ) = _
        rw [← Complex.ofReal_sub, hr]
      rw [dist_eq_norm, hdiff, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_sub_comm b a]
      have ht_le : |(t₁ : ℝ) - (t₂ : ℝ)| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [t₁.2.1, t₁.2.2, t₂.2.1, t₂.2.2]
      exact mul_le_of_le_one_left (abs_nonneg _) ht_le
    rw [dist_loopMetricOffPoint_eq, offLoopDist]
    have hle : min (loopPathEDist U G p.point.1 q.point.1) (ENNReal.ofReal (offLoopDistCap U)) ≤
        ENNReal.ofReal |a - b| :=
      (min_le_left _ _).trans ((iInf₂_le seg hadm).trans hediam)
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at htr
  have hinv_tendsto : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
    refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
      fun k ↦ ?_
    change (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) = (1 : ℝ) / ((k : ℝ) + 2)
    push_cast
    congr 1
    ring
  have hcauchy_x : CauchySeq (fun k ↦ (xSeq k : PrimeEndSpace U G)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hinv_tendsto (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [UniformSpace.Completion.dist_eq]
    have hm1 := hN m hm
    have hn1 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hm1 hn1
    have ha : |(-1 : ℝ) + 1 / ((m : ℝ) + 2)| < 1 := by
      have hle : 1 / ((m : ℝ) + 2) ≤ (1 / 2 : ℝ) :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
      rw [abs_lt]; constructor <;> linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 2) by positivity]
    have hb : |(-1 : ℝ) + 1 / ((n : ℝ) + 2)| < 1 := by
      have hle : 1 / ((n : ℝ) + 2) ≤ (1 / 2 : ℝ) :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
      rw [abs_lt]; constructor <;> linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
    refine (hdist_seg _ _ ha hb (xSeq m) (xSeq n) rfl rfl).trans_lt ?_
    rw [show ((-1 : ℝ) + 1 / ((m : ℝ) + 2)) - ((-1 : ℝ) + 1 / ((n : ℝ) + 2)) =
      1 / ((m : ℝ) + 2) - 1 / ((n : ℝ) + 2) by ring, abs_lt]
    constructor <;> linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 2) by positivity,
      show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
  have hcauchy_y : CauchySeq (fun k ↦ (ySeq k : PrimeEndSpace U G)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hinv_tendsto (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [UniformSpace.Completion.dist_eq]
    have hm1 := hN m hm
    have hn1 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hm1 hn1
    have hma1 : -2 ≤ (-1 : ℝ) - 1 / ((m : ℝ) + 2) := by
      have hle : 1 / ((m : ℝ) + 2) ≤ (1 / 2 : ℝ) :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
      linarith
    have hna1 : -2 ≤ (-1 : ℝ) - 1 / ((n : ℝ) + 2) := by
      have hle : 1 / ((n : ℝ) + 2) ≤ (1 / 2 : ℝ) :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
      linarith
    refine (hdist_out _ _ hma1 (by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 2) by positivity])
      hna1 (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity])
      (ySeq m) (ySeq n) rfl rfl).trans_lt ?_
    rw [show ((-1 : ℝ) - 1 / ((m : ℝ) + 2)) - ((-1 : ℝ) - 1 / ((n : ℝ) + 2)) =
      1 / ((n : ℝ) + 2) - 1 / ((m : ℝ) + 2) by ring, abs_lt]
    constructor <;> linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 2) by positivity,
      show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
  obtain ⟨p_in, hp_in⟩ := cauchySeq_tendsto_of_complete hcauchy_x
  obtain ⟨p_out, hp_out⟩ := cauchySeq_tendsto_of_complete hcauchy_y
  have hproj_in : primeEndProj U G p_in = -1 := by
    have ht1 : Tendsto (fun k ↦ primeEndProj U G (xSeq k : PrimeEndSpace U G))
        atTop (𝓝 (primeEndProj U G p_in)) :=
      ((lipschitzWith_primeEndProj hU_bdd G).continuous.tendsto p_in).comp hp_in
    have ht1' : Tendsto (fun k : ℕ ↦ (((-1 : ℝ) + 1 / ((k : ℝ) + 2) : ℝ) : ℂ))
        atTop (𝓝 (primeEndProj U G p_in)) :=
      ht1.congr fun k ↦ primeEndProj_coe hU_bdd G (xSeq k)
    have hreal : Tendsto (fun k : ℕ ↦ (-1 : ℝ) + 1 / ((k : ℝ) + 2)) atTop (𝓝 (-1 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (-1 : ℝ))).add hinv_tendsto
    have hc : Tendsto Complex.ofReal (𝓝 (-1 : ℝ)) (𝓝 (-1 : ℂ)) := by
      simpa using Complex.continuous_ofReal.tendsto (-1 : ℝ)
    exact tendsto_nhds_unique ht1' (hc.comp hreal)
  have hproj_out : primeEndProj U G p_out = -1 := by
    have ht1 : Tendsto (fun k ↦ primeEndProj U G (ySeq k : PrimeEndSpace U G))
        atTop (𝓝 (primeEndProj U G p_out)) :=
      ((lipschitzWith_primeEndProj hU_bdd G).continuous.tendsto p_out).comp hp_out
    have ht1' : Tendsto (fun k : ℕ ↦ (((-1 : ℝ) - 1 / ((k : ℝ) + 2) : ℝ) : ℂ))
        atTop (𝓝 (primeEndProj U G p_out)) :=
      ht1.congr fun k ↦ primeEndProj_coe hU_bdd G (ySeq k)
    have hreal : Tendsto (fun k : ℕ ↦ (-1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (𝓝 (-1 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (-1 : ℝ))).sub hinv_tendsto
    have hc : Tendsto Complex.ofReal (𝓝 (-1 : ℝ)) (𝓝 (-1 : ℂ)) := by
      simpa using Complex.continuous_ofReal.tendsto (-1 : ℝ)
    exact tendsto_nhds_unique ht1' (hc.comp hreal)
  have hsep : ∀ k : ℕ, dist (xSeq k : PrimeEndSpace U G) (ySeq k : PrimeEndSpace U G) =
      offLoopDistCap U := by
    intro k
    rw [UniformSpace.Completion.dist_eq, dist_loopMetricOffPoint_eq, offLoopDist]
    have hwx : loopWindingNumber unitCircleLoop (xSeq k).point.1 = 1 := by
      refine loopWindingNumber_unitCircleLoop_of_norm_lt ?_
      have hk1 : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      have hk2 : 1 / ((k : ℝ) + 2) ≤ (1 / 2 : ℝ) :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
      change ‖(((-1 : ℝ) + 1 / ((k : ℝ) + 2) : ℝ) : ℂ)‖ < 1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
    have hwy : loopWindingNumber unitCircleLoop (ySeq k).point.1 = 0 := by
      refine loopWindingNumber_unitCircleLoop_of_re_lt_neg_one ?_
      change ((-1 : ℝ) - 1 / ((k : ℝ) + 2)) < -1
      linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
    have htop : loopPathEDist U G (xSeq k).point.1 (ySeq k).point.1 = ⊤ :=
      loopPathEDist_eq_top_of_loopWindingNumber_ne (mem_singleton unitCircleLoop)
        ((xSeq k).point.2.2 unitCircleLoop (mem_singleton _))
        ((ySeq k).point.2.2 unitCircleLoop (mem_singleton _)) (by rw [hwx, hwy]; decide)
    rw [htop, min_top_left, ENNReal.toReal_ofReal (offLoopDistCap_pos U).le]
  have hp_ne : p_in ≠ p_out := by
    intro heq
    subst heq
    have hd_lim : Tendsto (fun k ↦ dist (xSeq k : PrimeEndSpace U G) (ySeq k : PrimeEndSpace U G))
        atTop (𝓝 (dist p_in p_in)) :=
      hp_in.dist hp_out
    simp only [hsep, dist_self] at hd_lim
    have hcap0 : offLoopDistCap U = 0 := tendsto_nhds_unique tendsto_const_nhds hd_lim
    linarith [offLoopDistCap_pos U]
  exact ⟨p_in, p_out, hp_ne, hproj_in, hproj_out⟩

/-! ### Section 4: Descending-Diameter Cluster Enumeration -/

/-- Auxiliary choice of a `diamFn`-maximizer in a set `R`, falling back to an arbitrary element or
`default` when `R` is empty or lacks a maximizer. -/
def chooseDiamMaximizer {α : Type*} [Inhabited α] (diamFn : α → ℝ) (R : Set α) : α :=
  @dite _ (∃ c ∈ R, ∀ c' ∈ R, diamFn c' ≤ diamFn c) (Classical.propDecidable _)
    (fun hmax ↦ Classical.choose hmax)
    (fun _ ↦ @dite _ R.Nonempty (Classical.propDecidable _)
      (fun hne ↦ Classical.choose hne) (fun _ ↦ default))

private lemma chooseDiamMaximizer_mem {α : Type*} [Inhabited α] {diamFn : α → ℝ} {R : Set α}
    (hne : R.Nonempty) : chooseDiamMaximizer diamFn R ∈ R := by
  classical
  dsimp only [chooseDiamMaximizer]
  split_ifs with hmax
  · exact (Classical.choose_spec hmax).1
  · exact Classical.choose_spec hne

private lemma chooseDiamMaximizer_spec {α : Type*} [Inhabited α] {diamFn : α → ℝ} {R : Set α}
    (hmax : ∃ c ∈ R, ∀ c' ∈ R, diamFn c' ≤ diamFn c) :
    chooseDiamMaximizer diamFn R ∈ R ∧
      ∀ c' ∈ R, diamFn c' ≤ diamFn (chooseDiamMaximizer diamFn R) := by
  classical
  have h : chooseDiamMaximizer diamFn R = Classical.choose hmax := by
    simp [chooseDiamMaximizer, hmax]
  rw [h]
  exact Classical.choose_spec hmax

private lemma exists_maximizer_of_upper_finite {α : Type*} {S R : Set α} (hRS : R ⊆ S)
    (hne : R.Nonempty) {diamFn : α → ℝ} (hnn : ∀ c ∈ S, 0 ≤ diamFn c)
    (hfin : ∀ ε : ℝ, 0 < ε → {c ∈ S | ε ≤ diamFn c}.Finite) :
    ∃ c ∈ R, ∀ c' ∈ R, diamFn c' ≤ diamFn c := by
  by_cases hpos : ∃ c₀ ∈ R, 0 < diamFn c₀
  · obtain ⟨c₀, hc₀R, hc₀_pos⟩ := hpos
    let T : Set α := {c ∈ R | diamFn c₀ ≤ diamFn c}
    have hT_fin : T.Finite := (hfin (diamFn c₀) hc₀_pos).subset fun c hc ↦ ⟨hRS hc.1, hc.2⟩
    have hT_ne : hT_fin.toFinset.Nonempty :=
      ⟨c₀, hT_fin.mem_toFinset.mpr ⟨hc₀R, le_rfl⟩⟩
    obtain ⟨c_max, hc_mem, hc_ge⟩ := hT_fin.toFinset.exists_max_image diamFn hT_ne
    have hcT : c_max ∈ T := hT_fin.mem_toFinset.mp hc_mem
    refine ⟨c_max, hcT.1, fun c' hc' ↦ ?_⟩
    by_cases hge : diamFn c₀ ≤ diamFn c'
    · exact hc_ge c' (hT_fin.mem_toFinset.mpr ⟨hc', hge⟩)
    · exact (le_of_not_ge hge).trans hcT.2
  · push Not at hpos
    obtain ⟨c₀, hc₀⟩ := hne
    refine ⟨c₀, hc₀, fun c' hc' ↦ ?_⟩
    have h0 : diamFn c₀ = 0 := le_antisymm (hpos c₀ hc₀) (hnn c₀ (hRS hc₀))
    rw [h0]
    exact hpos c' hc'

/-- Greedy descending-diameter sequence extracting elements of `S : Set α` in nonincreasing order
of `diamFn`, breaking ties arbitrarily (`0`-indexed). -/
def descendingDiamSeq {α : Type*} [Inhabited α] (diamFn : α → ℝ) (S : Set α) : ℕ → α
  | n =>
      let prev : Set α := {x | ∃ k : Fin n, descendingDiamSeq diamFn S k.1 = x}
      chooseDiamMaximizer diamFn (S \ prev)
termination_by n => n

/-- Definitional unfolding of `descendingDiamSeq` at step `n`. -/
lemma descendingDiamSeq_apply {α : Type*} [Inhabited α] (diamFn : α → ℝ) (S : Set α) (n : ℕ) :
    descendingDiamSeq diamFn S n =
      chooseDiamMaximizer diamFn
        (S \ {x | ∃ k : Fin n, descendingDiamSeq diamFn S k.1 = x}) := by
  rw [descendingDiamSeq]

private lemma rem_nonempty_of_lt_encard {α : Type*} [Inhabited α] (diamFn : α → ℝ) (S : Set α)
    (n : ℕ) (hn : (n : ℕ∞) < S.encard) :
    (S \ {x | ∃ k : Fin n, descendingDiamSeq diamFn S k.1 = x}).Nonempty := by
  classical
  let prev : Set α := range (fun k : Fin n ↦ descendingDiamSeq diamFn S k.1)
  change (S \ prev).Nonempty
  by_contra! hemp
  have hsub : S ⊆ prev := Set.sdiff_eq_empty.mp hemp
  have henc : S.encard ≤ prev.encard := Set.encard_le_encard hsub
  have hprev_le : prev.encard ≤ (n : ℕ∞) := by
    have hfin : prev.Finite := Set.finite_range _
    have heq := hfin.encard_eq_coe_toFinset_card
    rw [heq]
    have hcard : hfin.toFinset.card ≤ n := by
      calc hfin.toFinset.card
          ≤ (Finset.univ.image (fun k : Fin n ↦ descendingDiamSeq diamFn S k.1)).card := by
            refine Finset.card_le_card fun x hx ↦ ?_
            obtain ⟨k, rfl⟩ := hfin.mem_toFinset.mp hx
            exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
        _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
        _ = n := Fintype.card_fin n
    exact_mod_cast hcard
  exact (hn.trans_le (henc.trans hprev_le)).false

/-- Every index `n < S.encard` yields an element `descendingDiamSeq diamFn S n ∈ S` distinct from
all earlier selections. -/
theorem descendingDiamSeq_mem {α : Type*} [Inhabited α] {diamFn : α → ℝ} {S : Set α}
    {n : ℕ} (hn : (n : ℕ∞) < S.encard) :
    descendingDiamSeq diamFn S n ∈ S := by
  rw [descendingDiamSeq_apply]
  exact (chooseDiamMaximizer_mem (rem_nonempty_of_lt_encard diamFn S n hn)).1

/-- Pairwise distinctness of `descendingDiamSeq` across indices below `S.encard`. -/
theorem descendingDiamSeq_ne {α : Type*} [Inhabited α] {diamFn : α → ℝ} {S : Set α}
    {m n : ℕ} (hmn : m < n) (hn : (n : ℕ∞) < S.encard) :
    descendingDiamSeq diamFn S m ≠ descendingDiamSeq diamFn S n := by
  have hmem_rem : descendingDiamSeq diamFn S n ∈
      S \ {x | ∃ k : Fin n, descendingDiamSeq diamFn S k.1 = x} := by
    rw [descendingDiamSeq_apply]
    exact chooseDiamMaximizer_mem (rem_nonempty_of_lt_encard diamFn S n hn)
  intro heq
  exact hmem_rem.2 ⟨⟨m, hmn⟩, heq⟩

/-- **Descending-diameter monotonicity**: whenever `diamFn ≥ 0` on `S` and all upper level sets
`{c ∈ S | ε ≤ diamFn c}` (`ε > 0`) are finite (in particular whenever `S` is finite),
`descendingDiamSeq diamFn S` is nonincreasing in `diamFn` across all indices `< S.encard`. -/
theorem descendingDiamSeq_antitone {α : Type*} [Inhabited α] {diamFn : α → ℝ} {S : Set α}
    (hnn : ∀ c ∈ S, 0 ≤ diamFn c)
    (hfin : ∀ ε : ℝ, 0 < ε → {c ∈ S | ε ≤ diamFn c}.Finite)
    {m n : ℕ} (hmn : m ≤ n) (hn : (n : ℕ∞) < S.encard) :
    diamFn (descendingDiamSeq diamFn S n) ≤ diamFn (descendingDiamSeq diamFn S m) := by
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · exact le_rfl
  have hm : (m : ℕ∞) < S.encard := lt_trans (by exact_mod_cast hlt) hn
  have hne_m := rem_nonempty_of_lt_encard diamFn S m hm
  have hmax_m := exists_maximizer_of_upper_finite sdiff_subset hne_m hnn hfin
  have hspec_m : descendingDiamSeq diamFn S m ∈
      S \ {x | ∃ k : Fin m, descendingDiamSeq diamFn S k.1 = x} ∧
      ∀ c' ∈ S \ {x | ∃ k : Fin m, descendingDiamSeq diamFn S k.1 = x},
        diamFn c' ≤ diamFn (descendingDiamSeq diamFn S m) := by
    rw [descendingDiamSeq_apply]
    exact chooseDiamMaximizer_spec hmax_m
  refine hspec_m.2 (descendingDiamSeq diamFn S n) ⟨descendingDiamSeq_mem hn, ?_⟩
  rintro ⟨k, hk⟩
  exact descendingDiamSeq_ne (k.2.trans hlt) hn hk

end PrimeEndsAndClusters

end PlanarLoopGasket
