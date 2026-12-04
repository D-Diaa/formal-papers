module

public import PaperLib.AlgebraicGeometry.Arithmetic.IntegrableAdelicPicardCone.SemipositiveIntegrableMetrics
public import PaperLib.AlgebraicGeometry.Arithmetic.IntegrableAdelicPicardCone.AdelicHeightLimits
public import PaperLib.AlgebraicGeometry.Arithmetic.IntegrableAdelicPicardCone.RealPicardContinuity
public import TauCeti.NumberTheory.Height.Arakelov.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Perm

/-!
# Continuity of the Adelic Arithmetic Volume and Concrete Arakelov Witnesses
Unified Moriwaki continuity and compact Lipschitz regularity of the extended adelic arithmetic
volume on `V × AdelicMetricSpace w Y g₀` (including vanishing on the pseudo-effective boundary),
together with two sharp concrete Arakelov witnesses under strictly standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
1. **Canonical Weil adelic metric on `𝒪_{ℙ¹}(1)`**: squaring `[x : y] ↦ [x² : y²]` across all
   rational places `Option Nat.Primes`, exact `2⁻ᵏ` geometric decay from the Fubini–Study model
   metric to the canonical Weil metric, compatibility with `TauCeti.arakelovLogHeight`, and the
   exact classification of preperiodic points in `ℙ¹(ℚ)`.
2. **Real arithmetic Picard cone of `ℙ¹_ℤ × ℙ¹_ℤ`**: verification of `IsRealArithmeticPicardCone`
   in degree `3` (including the Yuan–Siu bigness inequality), explicit piecewise-cubic formula for
   `fujitaArakelovVol`, and an explicit compact box `[-1, M]³` straddling the big/volume-zero
   boundary with sharp uniform Lipschitz modulus `18 M²` (and `72` on `[-1, 2]³`).
-/

public section

universe u v
open Filter TopologicalSpace
open scoped Topology NNReal BigOperators

namespace PaperLib.AlgebraicGeometry.IntegrableAdelicPicardCone

/-! ### Section 1: Unified Moriwaki Continuity on `V × AdelicMetricSpace` -/

section UnifiedMoriwakiContinuity
variable {Ω : Type v} (w : PosPlaceWeights Ω) (Y : Ω → Type u)
  [∀ v, TopologicalSpace (Y v)] [∀ v, CompactSpace (Y v)]
  (g₀ : ∀ v : Ω, PosContinuousWeight (Y v))
/-- The set of adelic metrics in `AdelicMetricSpace w Y g₀` agreeing with `g₀` cofinitely. -/
def modelAdelicMetricSet : Set (AdelicMetricSpace w Y g₀) :=
  {g | ∀ᶠ v in Filter.cofinite, g.metric v = g₀ v}
/-- Definitional unfolding of `modelAdelicMetricSet`. -/
theorem modelAdelicMetricSet_def :
    modelAdelicMetricSet w Y g₀ = {g | ∀ᶠ v in Filter.cofinite, g.metric v = g₀ v} := by rfl
/-- Membership characterization for `modelAdelicMetricSet`. -/
@[simp, grind =] theorem mem_modelAdelicMetricSet (g : AdelicMetricSpace w Y g₀) :
    g ∈ modelAdelicMetricSet w Y g₀ ↔ ∀ᶠ v in Filter.cofinite, g.metric v = g₀ v := Iff.rfl
/-- The reference metric `AdelicMetricSpace.refMetric` belongs to `modelAdelicMetricSet`. -/
theorem refMetric_mem_modelAdelicMetricSet :
    (AdelicMetricSpace.refMetric (w := w) (g₀ := g₀)) ∈ modelAdelicMetricSet w Y g₀ := by
  rw [mem_modelAdelicMetricSet]
  exact Filter.Eventually.of_forall fun v ↦ AdelicMetricSpace.refMetric_metric v
/-- A twisted reference metric lies in `modelAdelicMetricSet` iff its potential is of model type. -/
theorem twist_mem_modelAdelicMetricSet_iff (φ : AdelicPotential w Y) :
    (AdelicMetricSpace.refMetric (w := w) (g₀ := g₀)).twist φ ∈ modelAdelicMetricSet w Y g₀ ↔
      IsModelTypeAdelicPotential φ := by
  rw [mem_modelAdelicMetricSet, isModelTypeAdelicPotential_iff]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun v ↦ ?_)
  simp only [AdelicMetricSpace.twist_metric, AdelicMetricSpace.refMetric_metric]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, PosContinuousWeight.twist_zero]⟩
  simpa only [logRatio_twist, logRatio_self] using congrArg (logRatio (g₀ v)) h
/-- **Density of Cofinitely-Reference Adelic Metrics** in `AdelicMetricSpace w Y g₀`, transferred
from `dense_isModelTypeAdelicPotential` along `adelicMetricSpaceEquiv`. -/
theorem dense_modelAdelicMetricSet : Dense (modelAdelicMetricSet w Y g₀) := by
  rw [Metric.dense_iff]; intro g r hr
  obtain ⟨φ, hφ_ball, hφ_mod⟩ :=
    Metric.dense_iff.mp (dense_isModelTypeAdelicPotential (w := w) (Y := Y))
      (adelicMetricSpaceEquiv w Y g₀ g) r hr
  refine ⟨(adelicMetricSpaceEquiv w Y g₀).symm φ, ?_, ?_⟩
  · rw [Metric.mem_ball] at hφ_ball ⊢
    rwa [← (adelicMetricSpaceEquiv w Y g₀).isometry.dist_eq, IsometryEquiv.apply_symm_apply]
  · rw [adelicMetricSpaceEquiv_symm_apply]
    exact (twist_mem_modelAdelicMetricSet_iff w Y g₀ φ).mpr hφ_mod
variable {w Y g₀}
/-- **Unified Moriwaki Global Continuity on `V × AdelicMetricSpace`**: `adelicVolLimit` from
`modelAdelicMetricSet` is jointly continuous everywhere on `V × AdelicMetricSpace w Y g₀`,
including the pseudo-effective boundary and all DSP/semipositive uniform adelic metric limits. -/
theorem continuous_adelicPicardVolLimit {V : Type*} [NormedAddCommGroup V]
    {volModel : V → AdelicMetricSpace w Y g₀ → ℝ} {geomVol : V → ℝ} {n : ℕ}
    (hgeom_nonneg : ∀ ξ : V, 0 ≤ geomVol ξ) (hgeom_cont : Continuous geomVol)
    (hMetric : ∀ ξ : V, ∀ g₁ ∈ modelAdelicMetricSet w Y g₀, ∀ g₂ ∈ modelAdelicMetricSet w Y g₀,
      |volModel ξ g₁ - volModel ξ g₂| ≤ (n : ℝ) * geomVol ξ * dist g₁ g₂)
    (hAlg : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧ ∀ g ∈ modelAdelicMetricSet w Y g₀,
      ∀ ξ₁ ∈ Metric.closedBall (0 : V) R, ∀ ξ₂ ∈ Metric.closedBall (0 : V) R,
        |volModel ξ₁ g - volModel ξ₂ g| ≤ L * dist ξ₁ ξ₂) :
    Continuous (fun p : V × AdelicMetricSpace w Y g₀ ↦
      adelicVolLimit (modelAdelicMetricSet w Y g₀) volModel p.1 p.2) :=
  continuous_adelicVolLimit (dense_modelAdelicMetricSet w Y g₀) hgeom_nonneg hMetric hgeom_cont hAlg
/-- **Unified Moriwaki Compact Lipschitz Regularity on `V × AdelicMetricSpace`**: on every compact
subset `K ⊆ V × AdelicMetricSpace w Y g₀`, the extended adelic volume is uniformly Lipschitz. -/
theorem exists_lipschitzOnWith_adelicPicardVolLimit_of_isCompact {V : Type*} [NormedAddCommGroup V]
    {volModel : V → AdelicMetricSpace w Y g₀ → ℝ} {geomVol : V → ℝ} {n : ℕ}
    (hgeom_nonneg : ∀ ξ : V, 0 ≤ geomVol ξ) (hgeom_cont : Continuous geomVol)
    (hMetric : ∀ ξ : V, ∀ g₁ ∈ modelAdelicMetricSet w Y g₀, ∀ g₂ ∈ modelAdelicMetricSet w Y g₀,
      |volModel ξ g₁ - volModel ξ g₂| ≤ (n : ℝ) * geomVol ξ * dist g₁ g₂)
    (hAlg : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧ ∀ g ∈ modelAdelicMetricSet w Y g₀,
      ∀ ξ₁ ∈ Metric.closedBall (0 : V) R, ∀ ξ₂ ∈ Metric.closedBall (0 : V) R,
        |volModel ξ₁ g - volModel ξ₂ g| ≤ L * dist ξ₁ ξ₂)
    {K : Set (V × AdelicMetricSpace w Y g₀)} (hK : IsCompact K) :
    ∃ L : ℝ≥0, LipschitzOnWith L
      (fun p : V × AdelicMetricSpace w Y g₀ ↦
        adelicVolLimit (modelAdelicMetricSet w Y g₀) volModel p.1 p.2) K :=
  exists_lipschitzOnWith_adelicVolLimit_of_isCompact (dense_modelAdelicMetricSet w Y g₀)
    hgeom_nonneg hMetric hgeom_cont hAlg hK
/-- **Boundary Vanishing of the Extended Adelic Volume**: if a model volume family vanishes on the
frontier of `psefCone` across a dense set `D`, its extension `adelicVolLimit` vanishes on
`frontier psefCone` for every `g : M`. -/
theorem adelicVolLimit_eq_zero_of_mem_frontier_psefCone
    {V M : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [PseudoMetricSpace M]
    {D : Set M} (hD : Dense D) {volModel : V → M → ℝ} {geomVol : V → ℝ} {n : ℕ}
    (hgeom_nonneg : ∀ ξ : V, 0 ≤ geomVol ξ)
    (hMetric : ∀ ξ : V, ∀ g₁ ∈ D, ∀ g₂ ∈ D,
      |volModel ξ g₁ - volModel ξ g₂| ≤ (n : ℝ) * geomVol ξ * dist g₁ g₂)
    {psefCone : PointedCone ℝ V}
    (hFrontier : ∀ ξ ∈ frontier (psefCone : Set V), ∀ g ∈ D, volModel ξ g = 0)
    {ξ : V} (hξ : ξ ∈ frontier (psefCone : Set V)) (g : M) :
    adelicVolLimit D volModel ξ g = 0 := by
  have hc : ∀ k : ℕ, ∃ x ∈ D, dist x g < 1 / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨x, hd, hxD⟩ := Metric.dense_iff.mp hD g (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨x, hxD, by simpa [Metric.mem_ball, dist_comm] using hd⟩
  choose gs hgsD hgsDist using hc
  have hgs : Tendsto gs atTop (𝓝 g) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ le_of_lt (hgsDist k)) tendsto_one_div_add_atTop_nhds_zero_nat)
  have htend := tendsto_adelicVolLimit hD hgeom_nonneg hMetric ξ hgsD hgs
  rw [show (fun k : ℕ ↦ volModel ξ (gs k)) = fun _ ↦ 0 from
    funext fun k ↦ hFrontier ξ hξ (gs k) (hgsD k)] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds
/-- **Boundary Vanishing from `fujitaArakelovVol` on `refMetric`**: if a model volume family on
`AdelicMetricSpace w Y g₀` agrees with `fujitaArakelovVol` on `refMetric` for a real arithmetic
Picard cone and `geomVol` vanishes on `frontier psefCone`, then `adelicVolLimit` vanishes on
`frontier psefCone` for every adelic metric `g`. -/
theorem adelicPicardVolLimit_eq_zero_of_mem_frontier_psefCone
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
    {psefCone nefCone : PointedCone ℝ V} {ampleClass : V}
    {arithInt : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ V) ℝ}
    (hS : IsRealArithmeticPicardCone n psefCone nefCone ampleClass arithInt)
    {volModel : V → AdelicMetricSpace w Y g₀ → ℝ} {geomVol : V → ℝ}
    (hgeom_nonneg : ∀ ξ : V, 0 ≤ geomVol ξ)
    (hMetric : ∀ ξ : V, ∀ g₁ ∈ modelAdelicMetricSet w Y g₀, ∀ g₂ ∈ modelAdelicMetricSet w Y g₀,
      |volModel ξ g₁ - volModel ξ g₂| ≤ (n : ℝ) * geomVol ξ * dist g₁ g₂)
    (hRef : ∀ ξ : V, volModel ξ AdelicMetricSpace.refMetric =
      fujitaArakelovVol psefCone nefCone arithInt ξ)
    (hgeom_zero : ∀ ξ ∈ frontier (psefCone : Set V), geomVol ξ = 0)
    {ξ : V} (hξ : ξ ∈ frontier (psefCone : Set V)) (g : AdelicMetricSpace w Y g₀) :
    adelicVolLimit (modelAdelicMetricSet w Y g₀) volModel ξ g = 0 := by
  have hsub := abs_adelicVolLimit_metric_sub_le (dense_modelAdelicMetricSet w Y g₀)
    hgeom_nonneg hMetric ξ g AdelicMetricSpace.refMetric
  have href : adelicVolLimit (modelAdelicMetricSet w Y g₀) volModel ξ AdelicMetricSpace.refMetric =
      0 := by
    rw [adelicVolLimit_eq_of_mem (dense_modelAdelicMetricSet w Y g₀) hgeom_nonneg hMetric ξ
      (refMetric_mem_modelAdelicMetricSet w Y g₀), hRef ξ,
      fujitaArakelovVol_eq_zero_of_mem_frontier_psefCone hS hξ]
  rw [href, sub_zero, hgeom_zero ξ hξ, mul_zero, zero_mul] at hsub
  exact abs_eq_zero.mp (le_antisymm hsub (abs_nonneg _))

end UnifiedMoriwakiContinuity

/-! ### Section 2: Canonical Weil Adelic Metric on `𝒪_{ℙ¹}(1)` and Preperiodic Points -/

section P1CanonicalMetricWitness
local instance instFactPrimeNatPrimes (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩
/-- Unit place weights indexed by the rational places `Option Nat.Primes`. -/
def ratPlaceWeights : PosPlaceWeights (Option Nat.Primes) where
  weight _ := 1
  weight_pos _ := zero_lt_one
/-- Place weight evaluation for `ratPlaceWeights`. -/
@[simp, grind =] theorem ratPlaceWeights_weight (v : Option Nat.Primes) :
    ratPlaceWeights.weight v = 1 := by rfl
/-- Compact local fiber of `ℙ¹` at each rational place `v : Option Nat.Primes`:
`OnePoint ℂ ≅ ℙ¹(ℂ)` at `none` and `ℤ_[p] ⊕ ℤ_[p]` at `some p`. -/
abbrev p1PlaceSpace : Option Nat.Primes → Type
  | none => OnePoint ℂ
  | some p => ℤ_[p] ⊕ ℤ_[p]
/-- Canonical topology on each compact fiber `p1PlaceSpace v`. -/
noncomputable instance instTopologicalSpaceP1PlaceSpace :
    ∀ v : Option Nat.Primes, TopologicalSpace (p1PlaceSpace v)
  | none => inferInstanceAs (TopologicalSpace (OnePoint ℂ))
  | some p => inferInstanceAs (TopologicalSpace (ℤ_[p] ⊕ ℤ_[p]))
/-- Compactness of every fiber `p1PlaceSpace v`. -/
instance instCompactSpaceP1PlaceSpace :
    ∀ v : Option Nat.Primes, CompactSpace (p1PlaceSpace v)
  | none => inferInstanceAs (CompactSpace (OnePoint ℂ))
  | some p => inferInstanceAs (CompactSpace (ℤ_[p] ⊕ ℤ_[p]))
private theorem tendsto_sq_coclosedCompact_complex :
    Tendsto (fun z : ℂ ↦ z ^ 2) (coclosedCompact ℂ) (coclosedCompact ℂ) := by
  rw [Filter.coclosedCompact_eq_cocompact,
    Filter.hasBasis_cocompact.tendsto_iff Filter.hasBasis_cocompact]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  let M : ℝ := max (Real.sqrt (max R 0)) 0 + 1
  refine ⟨Metric.closedBall (0 : ℂ) M, isCompact_closedBall 0 M, fun z hz hmem ↦ ?_⟩
  have hzM : M < ‖z‖ := by
    have hnot : ¬ dist z 0 ≤ M := by simpa [Metric.mem_closedBall] using hz
    rw [dist_zero_right] at hnot; linarith
  have h1 : Real.sqrt (max R 0) < ‖z‖ := by
    have : Real.sqrt (max R 0) ≤ max (Real.sqrt (max R 0)) 0 := le_max_left _ _; linarith
  have hsq : max R 0 < ‖z‖ ^ 2 := by
    have h2 : (Real.sqrt (max R 0)) ^ 2 < ‖z‖ ^ 2 := by nlinarith [Real.sqrt_nonneg (max R 0)]
    rwa [Real.sq_sqrt (le_max_right R 0)] at h2
  have hmem' : ‖z ^ 2‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
  rw [norm_pow] at hmem'; linarith [le_max_left R 0]
/-- Local squaring endomorphism `[x : y] ↦ [x² : y²]` on `p1PlaceSpace v` at every rational
place `v : Option Nat.Primes`. -/
noncomputable def p1SquaringMap : ∀ v : Option Nat.Primes, C(p1PlaceSpace v, p1PlaceSpace v)
  | none =>
    ⟨OnePoint.map (fun z : ℂ ↦ z ^ 2),
      OnePoint.continuous_map (continuous_pow 2) tendsto_sq_coclosedCompact_complex⟩
  | some p =>
    ⟨Sum.map (fun z : ℤ_[p] ↦ z ^ 2) (fun w : ℤ_[p] ↦ w ^ 2),
      (continuous_pow 2).sumMap (continuous_pow 2)⟩
/-- At the Archimedean place `none`, `p1SquaringMap` fixes `OnePoint.infty`. -/
theorem p1SquaringMap_none_infty :
    p1SquaringMap none (OnePoint.infty : OnePoint ℂ) = OnePoint.infty := by rfl
/-- At the Archimedean place `none`, `p1SquaringMap` squares affine coordinates. -/
theorem p1SquaringMap_none_some (z : ℂ) :
    p1SquaringMap none (z : OnePoint ℂ) = ((z ^ 2 : ℂ) : OnePoint ℂ) := by rfl
/-- At a finite place `some p`, `p1SquaringMap` squares the first chart. -/
theorem p1SquaringMap_some_inl (p : Nat.Primes) (z : ℤ_[p]) :
    p1SquaringMap (some p) (Sum.inl z) = Sum.inl (z ^ 2) := by rfl
/-- At a finite place `some p`, `p1SquaringMap` squares the second chart. -/
theorem p1SquaringMap_some_inr (p : Nat.Primes) (w : ℤ_[p]) :
    p1SquaringMap (some p) (Sum.inr w) = Sum.inr (w ^ 2) := by rfl
private noncomputable def p1SqArchPow (k : ℕ) : C(OnePoint ℂ, OnePoint ℂ) :=
  ⟨(p1SquaringMap none)^[k], (p1SquaringMap none).continuous.iterate k⟩
/-- Iterates of `p1SquaringMap none` fix `OnePoint.infty`. -/
theorem p1SquaringMap_none_iterate_infty (k : ℕ) :
    (p1SquaringMap none)^[k] (OnePoint.infty : OnePoint ℂ) = OnePoint.infty := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, p1SquaringMap_none_infty]
/-- Iterates of `p1SquaringMap none` raise affine coordinates to the `2^k`-th power. -/
theorem p1SquaringMap_none_iterate_some (k : ℕ) (z : ℂ) :
    (p1SquaringMap none)^[k] (z : OnePoint ℂ) = ((z ^ (2 ^ k) : ℂ) : OnePoint ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, p1SquaringMap_none_some, ← pow_mul, ← pow_succ]
/-- Reference Weil adelic metric weight `1` at every rational place. -/
noncomputable def p1WeilMetric : ∀ v : Option Nat.Primes, PosContinuousWeight (p1PlaceSpace v) :=
  fun _ ↦ 1
/-- Evaluation of `p1WeilMetric` at any place `v`. -/
@[simp, grind =] theorem p1WeilMetric_apply (v : Option Nat.Primes) : p1WeilMetric v = 1 := by rfl
private theorem fubiniStudyArchPot_aux_pos (z : ℂ) :
    0 < Real.sqrt (1 + ‖z‖ ^ 2) / max 1 ‖z‖ :=
  div_pos (Real.sqrt_pos.mpr (by positivity)) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
private theorem fubiniStudyArchPot_aux_continuous :
    Continuous (fun z : ℂ ↦ Real.log (Real.sqrt (1 + ‖z‖ ^ 2) / max 1 ‖z‖)) :=
  (((continuous_const.add (continuous_norm.pow 2)).sqrt).div
    (continuous_const.max continuous_norm)
    (fun z ↦ (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖z‖)).ne')).log
    fun z ↦ (fubiniStudyArchPot_aux_pos z).ne'
private theorem fubiniStudyArchPot_aux_tendsto :
    Tendsto (fun z : ℂ ↦ Real.log (Real.sqrt (1 + ‖z‖ ^ 2) / max 1 ‖z‖))
      (coclosedCompact ℂ) (𝓝 0) := by
  rw [Filter.coclosedCompact_eq_cocompact, Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.eventually_iff, Filter.mem_cocompact]
  let M : ℝ := max 1 (Real.sqrt (1 / ε)) + 1
  refine ⟨Metric.closedBall (0 : ℂ) M, isCompact_closedBall 0 M, fun z hz ↦ ?_⟩
  have hzM : M < ‖z‖ := by
    have hnot : ¬ dist z 0 ≤ M := by simpa [Metric.mem_closedBall] using hz
    rw [dist_zero_right] at hnot; linarith
  have hz1 : 1 < ‖z‖ := by
    have : (1 : ℝ) ≤ max 1 (Real.sqrt (1 / ε)) := le_max_left _ _; linarith
  have hz0 : 0 < ‖z‖ := lt_trans zero_lt_one hz1
  have hmax : max (1 : ℝ) ‖z‖ = ‖z‖ := max_eq_right hz1.le
  have hge1 : 1 ≤ Real.sqrt (1 + ‖z‖ ^ 2) / ‖z‖ := by
    rw [one_le_div hz0]
    calc ‖z‖ = Real.sqrt (‖z‖ ^ 2) := (Real.sqrt_sq hz0.le).symm
      _ ≤ Real.sqrt (1 + ‖z‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hsq : (Real.sqrt (1 + ‖z‖ ^ 2) / ‖z‖) ^ 2 = 1 + ‖z‖⁻¹ ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by positivity), add_div, div_self (pow_pos hz0 2).ne',
      one_div, inv_pow, add_comm]
  have hlog_eq : Real.log (Real.sqrt (1 + ‖z‖ ^ 2) / ‖z‖) = Real.log (1 + ‖z‖⁻¹ ^ 2) / 2 := by
    have h2 : Real.log ((Real.sqrt (1 + ‖z‖ ^ 2) / ‖z‖) ^ 2) =
        2 * Real.log (Real.sqrt (1 + ‖z‖ ^ 2) / ‖z‖) := by rw [Real.log_pow]; norm_num
    rw [hsq] at h2; linarith
  have hlog_le : Real.log (1 + ‖z‖⁻¹ ^ 2) ≤ ‖z‖⁻¹ ^ 2 := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + ‖z‖⁻¹ ^ 2)]
  have hinv_lt : ‖z‖⁻¹ ^ 2 < ε := by
    have hrt : Real.sqrt (1 / ε) < ‖z‖ := by
      have : Real.sqrt (1 / ε) ≤ max 1 (Real.sqrt (1 / ε)) := le_max_right _ _; linarith
    have h1 : 1 / ε < ‖z‖ ^ 2 := by
      have hsq' : (Real.sqrt (1 / ε)) ^ 2 < ‖z‖ ^ 2 := by nlinarith [Real.sqrt_nonneg (1 / ε)]
      rwa [Real.sq_sqrt (by positivity)] at hsq'
    rw [inv_pow, inv_lt_comm₀ (pow_pos hz0 2) hε, ← one_div]; exact h1
  change dist (Real.log (Real.sqrt (1 + ‖z‖ ^ 2) / max 1 ‖z‖)) 0 < ε
  rw [Real.dist_eq, sub_zero, hmax, abs_of_nonneg (Real.log_nonneg hge1), hlog_eq]; linarith
/-- Archimedean Fubini–Study relative potential on `ℙ¹(ℂ) = OnePoint ℂ`. -/
noncomputable def fubiniStudyArchPot : C(OnePoint ℂ, ℝ) :=
  OnePoint.continuousMapMk ⟨_, fubiniStudyArchPot_aux_continuous⟩ 0 fubiniStudyArchPot_aux_tendsto
/-- Evaluation of `fubiniStudyArchPot` at `OnePoint.infty`. -/
@[simp, grind =] theorem fubiniStudyArchPot_infty :
    fubiniStudyArchPot (OnePoint.infty : OnePoint ℂ) = 0 := by rfl
/-- Evaluation of `fubiniStudyArchPot` at an affine point `(z : OnePoint ℂ)`. -/
@[simp, grind =] theorem fubiniStudyArchPot_some (z : ℂ) :
    fubiniStudyArchPot (z : OnePoint ℂ) = Real.log (Real.sqrt (1 + ‖z‖ ^ 2) / max 1 ‖z‖) := by
  rfl
/-- Exact value of `fubiniStudyArchPot` at `z = 1`. -/
theorem fubiniStudyArchPot_one :
    fubiniStudyArchPot ((1 : ℂ) : OnePoint ℂ) = Real.log 2 / 2 := by
  rw [fubiniStudyArchPot_some, norm_one, one_pow, max_self, div_one,
    show (1 : ℝ) + 1 = 2 by norm_num, Real.log_sqrt (by norm_num)]
/-- Nonnegativity of `fubiniStudyArchPot` everywhere on `OnePoint ℂ`. -/
theorem fubiniStudyArchPot_nonneg (x : OnePoint ℂ) : 0 ≤ fubiniStudyArchPot x := by
  induction x using OnePoint.rec with
  | infty => rw [fubiniStudyArchPot_infty]
  | coe z =>
    rw [fubiniStudyArchPot_some]; apply Real.log_nonneg
    have hMpos : (0 : ℝ) < max 1 ‖z‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    rw [one_le_div hMpos]
    calc max 1 ‖z‖ = Real.sqrt ((max 1 ‖z‖) ^ 2) := (Real.sqrt_sq hMpos.le).symm
      _ ≤ Real.sqrt (1 + ‖z‖ ^ 2) := Real.sqrt_le_sqrt (by
          rcases le_total 1 ‖z‖ with h | h
          · rw [max_eq_right h]; linarith
          · rw [max_eq_left h]; nlinarith [norm_nonneg z])
/-- Uniform upper bound `fubiniStudyArchPot x ≤ Real.log 2 / 2` on `OnePoint ℂ`. -/
theorem fubiniStudyArchPot_le (x : OnePoint ℂ) : fubiniStudyArchPot x ≤ Real.log 2 / 2 := by
  induction x using OnePoint.rec with
  | infty => rw [fubiniStudyArchPot_infty]; positivity
  | coe z =>
    rw [fubiniStudyArchPot_some, ← Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    refine Real.log_le_log (fubiniStudyArchPot_aux_pos z) ?_
    have hMpos : (0 : ℝ) < max 1 ‖z‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    rw [div_le_iff₀ hMpos, ← Real.sqrt_sq hMpos.le, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    refine Real.sqrt_le_sqrt ?_
    rcases le_total 1 ‖z‖ with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith [norm_nonneg z]
/-- Exact supremum norm of `fubiniStudyArchPot`. -/
@[simp, grind =] theorem localSupNorm_fubiniStudyArchPot :
    localSupNorm fubiniStudyArchPot = Real.log 2 / 2 := by
  refine le_antisymm ?_ ?_
  · refine localSupNorm_le (by positivity) fun x ↦ ?_
    rw [abs_of_nonneg (fubiniStudyArchPot_nonneg x)]; exact fubiniStudyArchPot_le x
  · calc Real.log 2 / 2 = |fubiniStudyArchPot ((1 : ℂ) : OnePoint ℂ)| := by
          rw [fubiniStudyArchPot_one, abs_of_nonneg (by positivity)]
      _ ≤ localSupNorm fubiniStudyArchPot := abs_le_localSupNorm fubiniStudyArchPot _
/-- Adelic potential of the Fubini–Study metric relative to the Weil metric on `ℙ¹`. -/
noncomputable def p1FubiniStudyPot : AdelicPotential ratPlaceWeights p1PlaceSpace where
  toFun
    | none => fubiniStudyArchPot
    | some _ => 0
  summable_weight_mul_norm := by
    refine summable_of_ne_finset_zero (s := {none}) fun v hv ↦ ?_
    cases v with
    | none => exact absurd (Finset.mem_singleton_self none) hv
    | some p => simp
/-- Evaluation of `p1FubiniStudyPot` at `none`. -/
@[simp, grind =] theorem p1FubiniStudyPot_none :
    p1FubiniStudyPot.toFun none = fubiniStudyArchPot := by rfl
/-- Evaluation of `p1FubiniStudyPot` at every finite place `some p`. -/
@[simp, grind =] theorem p1FubiniStudyPot_some (p : Nat.Primes) :
    p1FubiniStudyPot.toFun (some p) = 0 := by rfl
/-- The Fubini–Study adelic metric on `𝒪_{ℙ¹}(1)` inside `AdelicMetricSpace`. -/
noncomputable def p1FubiniStudyMetric :
    AdelicMetricSpace ratPlaceWeights p1PlaceSpace p1WeilMetric :=
  AdelicMetricSpace.refMetric.twist p1FubiniStudyPot
/-- Definitional unfolding of `p1FubiniStudyMetric`. -/
theorem p1FubiniStudyMetric_def :
    p1FubiniStudyMetric = AdelicMetricSpace.refMetric.twist p1FubiniStudyPot := by rfl
/-- The Fubini–Study metric belongs to `modelAdelicMetricSet`. -/
theorem p1FubiniStudyMetric_mem_modelAdelicMetricSet :
    p1FubiniStudyMetric ∈ modelAdelicMetricSet ratPlaceWeights p1PlaceSpace p1WeilMetric := by
  rw [p1FubiniStudyMetric_def, twist_mem_modelAdelicMetricSet_iff, isModelTypeAdelicPotential_iff,
    Filter.eventually_cofinite]
  refine (Set.finite_singleton (none : Option Nat.Primes)).subset fun v hv ↦ ?_
  cases v with
  | none => exact Set.mem_singleton none
  | some p => exact absurd (p1FubiniStudyPot_some p) hv
private theorem p1TateIter_relPotential_none (k : ℕ) :
    (AdelicMetricSpace.refMetric.relPotential
      ((tateMetricOp p1SquaringMap 2 (0 : AdelicPotential ratPlaceWeights p1PlaceSpace))^[k]
        p1FubiniStudyMetric)).toFun none =
      ((2 : ℝ)⁻¹) ^ k • (fubiniStudyArchPot.comp (p1SqArchPow k)) := by
  induction k with
  | zero =>
    rw [Function.iterate_zero_apply, p1FubiniStudyMetric_def, AdelicMetricSpace.relPotential_twist,
      p1FubiniStudyPot_none]
    ext x; simp [p1SqArchPow]
  | succ k ih =>
    rw [Function.iterate_succ_apply', tateMetricOp_relPotential, tatePotentialOp_toFun, ih]
    ext x
    change (2 : ℝ)⁻¹ * (((2 : ℝ)⁻¹) ^ k * fubiniStudyArchPot
        ((p1SquaringMap none)^[k] (p1SquaringMap none x)) + 0) =
      ((2 : ℝ)⁻¹) ^ (k + 1) * fubiniStudyArchPot ((p1SquaringMap none)^[k + 1] x)
    rw [← Function.iterate_succ_apply, pow_succ']; ring
private theorem p1TateIter_relPotential_some (k : ℕ) (p : Nat.Primes) :
    (AdelicMetricSpace.refMetric.relPotential
      ((tateMetricOp p1SquaringMap 2 (0 : AdelicPotential ratPlaceWeights p1PlaceSpace))^[k]
        p1FubiniStudyMetric)).toFun (some p) = 0 := by
  induction k with
  | zero => simp [p1FubiniStudyMetric_def]
  | succ k ih =>
    rw [Function.iterate_succ_apply', tateMetricOp_relPotential, tatePotentialOp_toFun, ih]
    ext x; simp
/-- **Exact Geometric Decay to the Canonical Weil Metric**: after `k` Tate iterations of squaring
from the Fubini–Study metric, the distance to the Weil metric is exactly `2⁻ᵏ · (log 2 / 2)`. -/
theorem p1TateIter_dist_weil_exact (k : ℕ) :
    dist ((tateMetricOp p1SquaringMap 2 (0 : AdelicPotential ratPlaceWeights p1PlaceSpace))^[k]
      p1FubiniStudyMetric) AdelicMetricSpace.refMetric = ((2 : ℝ)⁻¹) ^ k * (Real.log 2 / 2) := by
  let g := (tateMetricOp p1SquaringMap 2 (0 : AdelicPotential ratPlaceWeights p1PlaceSpace))^[k]
    p1FubiniStudyMetric
  have hdist : dist g AdelicMetricSpace.refMetric =
      ‖AdelicMetricSpace.refMetric.relPotential g‖ := by
    rw [dist_comm, ← AdelicMetricSpace.twist_relPotential AdelicMetricSpace.refMetric g,
      AdelicMetricSpace.dist_twist, AdelicMetricSpace.relPotential_twist]
  rw [hdist, AdelicPotential.norm_eq, tsum_eq_single (none : Option Nat.Primes)]
  · rw [ratPlaceWeights_weight, one_mul, p1TateIter_relPotential_none, localSupNorm_smul,
      abs_of_nonneg (by positivity)]
    congr 1
    refine le_antisymm ?_ ?_
    · refine localSupNorm_le (by positivity) fun x ↦ ?_
      rw [ContinuousMap.comp_apply, abs_of_nonneg (fubiniStudyArchPot_nonneg _)]
      exact fubiniStudyArchPot_le _
    · calc Real.log 2 / 2 =
            |(fubiniStudyArchPot.comp (p1SqArchPow k)) ((1 : ℂ) : OnePoint ℂ)| := by
            change Real.log 2 / 2 =
              |fubiniStudyArchPot ((p1SquaringMap none)^[k] ((1 : ℂ) : OnePoint ℂ))|
            rw [p1SquaringMap_none_iterate_some, one_pow, fubiniStudyArchPot_one,
              abs_of_nonneg (by positivity)]
        _ ≤ localSupNorm (fubiniStudyArchPot.comp (p1SqArchPow k)) := abs_le_localSupNorm _ _
  · intro v hv
    cases v with
    | none => exact absurd rfl hv
    | some p => rw [p1TateIter_relPotential_some, localSupNorm_zero, mul_zero]
private theorem fubiniStudy_step_formula (z : ℂ) :
    fubiniStudyArchPot (z : OnePoint ℂ) -
        (2 : ℝ)⁻¹ * fubiniStudyArchPot ((z ^ 2 : ℂ) : OnePoint ℂ) =
      Real.log ((1 + ‖z‖ ^ 2) ^ 2 / (1 + ‖z‖ ^ 4)) / 4 := by
  rw [fubiniStudyArchPot_some, fubiniStudyArchPot_some, norm_pow]
  have hMpos : (0 : ℝ) < max 1 ‖z‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM2 : max (1 : ℝ) (‖z‖ ^ 2) = (max 1 ‖z‖) ^ 2 := by
    rcases le_total 1 ‖z‖ with h | h
    · rw [max_eq_right h, max_eq_right (by nlinarith)]
    · rw [max_eq_left h, one_pow, max_eq_left (by nlinarith [norm_nonneg z])]
  rw [hM2]
  have ha : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have hb : 0 < 1 + (‖z‖ ^ 2) ^ 2 := by positivity
  have hlog1 : Real.log (Real.sqrt (1 + ‖z‖ ^ 2) / max 1 ‖z‖) =
      Real.log (1 + ‖z‖ ^ 2) / 2 - Real.log (max 1 ‖z‖) := by
    rw [Real.log_div (Real.sqrt_pos.mpr ha).ne' hMpos.ne', Real.log_sqrt ha.le]
  have hlog2 : Real.log (Real.sqrt (1 + (‖z‖ ^ 2) ^ 2) / (max 1 ‖z‖) ^ 2) =
      Real.log (1 + ‖z‖ ^ 4) / 2 - 2 * Real.log (max 1 ‖z‖) := by
    rw [Real.log_div (Real.sqrt_pos.mpr hb).ne' (pow_pos hMpos 2).ne', Real.log_sqrt hb.le,
      Real.log_pow, show (‖z‖ ^ 2) ^ 2 = ‖z‖ ^ 4 by ring]; norm_num
  have hlog3 : Real.log ((1 + ‖z‖ ^ 2) ^ 2 / (1 + ‖z‖ ^ 4)) =
      2 * Real.log (1 + ‖z‖ ^ 2) - Real.log (1 + ‖z‖ ^ 4) := by
    rw [Real.log_div (pow_pos ha 2).ne' (by positivity), Real.log_pow]; norm_num
  rw [hlog1, hlog2, hlog3]; ring
/-- **Exact Step Distance for Tate Iteration on `ℙ¹`**: consecutive Tate iterates from the
Fubini–Study metric satisfy `dist (T^[k+1] g_FS) (T^[k] g_FS) = 2⁻ᵏ · (log 2 / 4)`. -/
theorem p1TateIter_step_dist_exact (k : ℕ) :
    dist ((tateMetricOp p1SquaringMap 2 (0 : AdelicPotential ratPlaceWeights p1PlaceSpace))^[k + 1]
        p1FubiniStudyMetric)
      ((tateMetricOp p1SquaringMap 2 (0 : AdelicPotential ratPlaceWeights p1PlaceSpace))^[k]
        p1FubiniStudyMetric) = ((2 : ℝ)⁻¹) ^ k * (Real.log 2 / 4) := by
  let T := tateMetricOp (g₀ := p1WeilMetric) p1SquaringMap 2
    (0 : AdelicPotential ratPlaceWeights p1PlaceSpace)
  let φ₁ := AdelicMetricSpace.refMetric.relPotential (T^[k + 1] p1FubiniStudyMetric)
  let φ₀ := AdelicMetricSpace.refMetric.relPotential (T^[k] p1FubiniStudyMetric)
  have hdist : dist (T^[k + 1] p1FubiniStudyMetric) (T^[k] p1FubiniStudyMetric) = dist φ₀ φ₁ := by
    rw [dist_comm,
      ← (adelicMetricSpaceEquiv ratPlaceWeights p1PlaceSpace p1WeilMetric).isometry.dist_eq,
      adelicMetricSpaceEquiv_apply, adelicMetricSpaceEquiv_apply]
  rw [hdist, AdelicPotential.dist_eq, tsum_eq_single (none : Option Nat.Primes)]
  · rw [ratPlaceWeights_weight, one_mul]
    let gDiff : C(OnePoint ℂ, ℝ) :=
      fubiniStudyArchPot - (2 : ℝ)⁻¹ • fubiniStudyArchPot.comp (p1SqArchPow 1)
    have hdiff_eq : φ₀.toFun none - φ₁.toFun none =
        ((2 : ℝ)⁻¹) ^ k • gDiff.comp (p1SqArchPow k) := by
      have h0 : φ₀.toFun none = ((2 : ℝ)⁻¹) ^ k • fubiniStudyArchPot.comp (p1SqArchPow k) :=
        p1TateIter_relPotential_none k
      have h1 : φ₁.toFun none =
          ((2 : ℝ)⁻¹) ^ (k + 1) • fubiniStudyArchPot.comp (p1SqArchPow (k + 1)) :=
        p1TateIter_relPotential_none (k + 1)
      rw [h0, h1]; ext x
      change ((2 : ℝ)⁻¹) ^ k * fubiniStudyArchPot ((p1SquaringMap none)^[k] x) -
          ((2 : ℝ)⁻¹) ^ (k + 1) * fubiniStudyArchPot ((p1SquaringMap none)^[k + 1] x) =
        ((2 : ℝ)⁻¹) ^ k * (fubiniStudyArchPot ((p1SquaringMap none)^[k] x) -
          (2 : ℝ)⁻¹ * fubiniStudyArchPot (p1SquaringMap none ((p1SquaringMap none)^[k] x)))
      rw [Function.iterate_succ_apply' (p1SquaringMap none) k x, pow_succ]; ring
    rw [hdiff_eq, localSupNorm_smul, abs_of_nonneg (by positivity)]
    congr 1
    have hgDiff_bounds : ∀ y : OnePoint ℂ, 0 ≤ gDiff y ∧ gDiff y ≤ Real.log 2 / 4 := by
      intro y
      induction y using OnePoint.rec with
      | infty =>
        have h0 : gDiff OnePoint.infty = 0 := by
          change fubiniStudyArchPot OnePoint.infty -
            (2 : ℝ)⁻¹ * fubiniStudyArchPot (p1SquaringMap none OnePoint.infty) = 0
          rw [p1SquaringMap_none_infty, fubiniStudyArchPot_infty]; ring
        rw [h0]; exact ⟨le_rfl, by positivity⟩
      | coe z =>
        have hval : gDiff (z : OnePoint ℂ) =
            Real.log ((1 + ‖z‖ ^ 2) ^ 2 / (1 + ‖z‖ ^ 4)) / 4 := by
          change fubiniStudyArchPot (z : OnePoint ℂ) -
            (2 : ℝ)⁻¹ * fubiniStudyArchPot (p1SquaringMap none (z : OnePoint ℂ)) = _
          rw [p1SquaringMap_none_some]; exact fubiniStudy_step_formula z
        rw [hval]
        have hden : 0 < 1 + ‖z‖ ^ 4 := by positivity
        have hge1 : 1 ≤ (1 + ‖z‖ ^ 2) ^ 2 / (1 + ‖z‖ ^ 4) := by
          rw [one_le_div hden]; nlinarith [sq_nonneg ‖z‖]
        have hle2 : (1 + ‖z‖ ^ 2) ^ 2 / (1 + ‖z‖ ^ 4) ≤ 2 := by
          rw [div_le_iff₀ hden]; nlinarith [sq_nonneg (1 - ‖z‖ ^ 2)]
        exact ⟨div_nonneg (Real.log_nonneg hge1) (by norm_num),
          div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hle2) (by norm_num)⟩
    refine le_antisymm ?_ ?_
    · refine localSupNorm_le (by positivity) fun x ↦ ?_
      have hb := hgDiff_bounds (p1SqArchPow k x)
      rw [ContinuousMap.comp_apply, abs_of_nonneg hb.1]; exact hb.2
    · calc Real.log 2 / 4 =
            |(gDiff.comp (p1SqArchPow k)) ((1 : ℂ) : OnePoint ℂ)| := by
            change Real.log 2 / 4 =
              |fubiniStudyArchPot ((p1SquaringMap none)^[k] ((1 : ℂ) : OnePoint ℂ)) -
                (2 : ℝ)⁻¹ * fubiniStudyArchPot (p1SquaringMap none
                  ((p1SquaringMap none)^[k] ((1 : ℂ) : OnePoint ℂ)))|
            rw [p1SquaringMap_none_iterate_some, one_pow, p1SquaringMap_none_some, one_pow,
              fubiniStudyArchPot_one,
              show Real.log 2 / 2 - (2 : ℝ)⁻¹ * (Real.log 2 / 2) = Real.log 2 / 4 by ring,
              abs_of_nonneg (by positivity)]
        _ ≤ localSupNorm (gDiff.comp (p1SqArchPow k)) := abs_le_localSupNorm _ _
  · intro v hv
    cases v with
    | none => exact absurd rfl hv
    | some p =>
      simp only [φ₀, φ₁, T, p1TateIter_relPotential_some, sub_self, localSupNorm_zero, mul_zero]
/-- **Canonical Dynamical Metric on `ℙ¹` Equals the Weil Metric**: the unique fixed point of
`tateMetricOp p1SquaringMap 2 0` is `AdelicMetricSpace.refMetric`. -/
theorem p1TateCanonicalMetric_eq_weil :
    tateCanonicalMetric (g₀ := p1WeilMetric) p1SquaringMap (q := 2) (by norm_num)
      (0 : AdelicPotential ratPlaceWeights p1PlaceSpace) = AdelicMetricSpace.refMetric := by
  symm
  refine tateCanonicalMetric_unique (g₀ := p1WeilMetric) p1SquaringMap (q := 2) (by norm_num) 0 ?_
  let r : AdelicMetricSpace ratPlaceWeights p1PlaceSpace p1WeilMetric := AdelicMetricSpace.refMetric
  change tateMetricOp p1SquaringMap 2 0 r = r
  rw [tateMetricOp_def, adelicMetricSpaceEquiv_apply, adelicMetricSpaceEquiv_symm_apply]
  have hzero :
      tatePotentialOp p1SquaringMap 2 (0 : AdelicPotential ratPlaceWeights p1PlaceSpace)
        (r.relPotential r) = 0 := by ext v x; simp
  change r.twist (tatePotentialOp p1SquaringMap 2 0 (r.relPotential r)) = r
  rw [hzero, AdelicMetricSpace.twist_zero]
/-- Coprime integer pairs `(fst, snd) ∈ ℤ × ℤ` with `gcd(fst, snd) = 1`, representing
`[fst : snd] ∈ ℙ¹(ℚ)`. -/
@[ext]
structure CoprimeIntPair where
  /-- First homogeneous integer coordinate. -/
  fst : ℤ
  /-- Second homogeneous integer coordinate. -/
  snd : ℤ
  /-- Coprimality condition `gcd(fst, snd) = 1`. -/
  coprime : Int.gcd fst snd = 1

/-- Squaring endomorphism `[a : b] ↦ [a² : b²]` on `CoprimeIntPair`. -/
def coprimeSq (p : CoprimeIntPair) : CoprimeIntPair where
  fst := p.fst ^ 2
  snd := p.snd ^ 2
  coprime := by
    have hcop : Nat.Coprime p.fst.natAbs p.snd.natAbs := p.coprime
    simpa only [Int.gcd, Int.natAbs_pow] using hcop.pow 2 2

/-- First coordinate of `coprimeSq`. -/
@[simp, grind =] theorem coprimeSq_fst (p : CoprimeIntPair) :
    (coprimeSq p).fst = p.fst ^ 2 := by rfl

/-- Second coordinate of `coprimeSq`. -/
@[simp, grind =] theorem coprimeSq_snd (p : CoprimeIntPair) :
    (coprimeSq p).snd = p.snd ^ 2 := by rfl

/-- Logarithmic Arakelov (Fubini–Study) height on `ℙ¹(ℚ)` via `TauCeti.arakelovLogHeight`. -/
noncomputable def p1ArakelovHeight (p : CoprimeIntPair) : ℝ :=
  TauCeti.arakelovLogHeight ![(p.fst : ℚ), (p.snd : ℚ)]
/-- Definitional unfolding of `p1ArakelovHeight`. -/
theorem p1ArakelovHeight_def (p : CoprimeIntPair) :
    p1ArakelovHeight p = TauCeti.arakelovLogHeight ![(p.fst : ℚ), (p.snd : ℚ)] := by rfl
/-- Logarithmic Weil height `log (max |a| |b|)` on `CoprimeIntPair`. -/
noncomputable def p1WeilHeight (p : CoprimeIntPair) : ℝ :=
  Real.log (max |(p.fst : ℝ)| |(p.snd : ℝ)|)
/-- Definitional unfolding of `p1WeilHeight`. -/
theorem p1WeilHeight_def (p : CoprimeIntPair) :
    p1WeilHeight p = Real.log (max |(p.fst : ℝ)| |(p.snd : ℝ)|) := by rfl
private theorem coprimeIntPair_ne_zero (p : CoprimeIntPair) : p.fst ≠ 0 ∨ p.snd ≠ 0 := by
  by_contra h; push Not at h
  have hg := p.coprime; rw [h.1, h.2] at hg; norm_num at hg
private theorem coprimeIntPair_one_le_max_abs (p : CoprimeIntPair) :
    (1 : ℝ) ≤ max |(p.fst : ℝ)| |(p.snd : ℝ)| := by
  rcases coprimeIntPair_ne_zero p with h | h
  · exact le_trans (by exact_mod_cast Int.one_le_abs h) (le_max_left _ _)
  · exact le_trans (by exact_mod_cast Int.one_le_abs h) (le_max_right _ _)
/-- Explicit closed form of `p1ArakelovHeight` as `log √(a² + b²)` via `TauCeti`. -/
theorem p1ArakelovHeight_eq_log_sqrt (p : CoprimeIntPair) :
    p1ArakelovHeight p = Real.log (Real.sqrt ((p.fst : ℝ) ^ 2 + (p.snd : ℝ) ^ 2)) := by
  let x : Fin 2 → ℤ := ![p.fst, p.snd]
  have hx_gcd : Finset.univ.gcd x = 1 := by
    have hfin : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    rw [hfin, Finset.gcd_insert, Finset.gcd_singleton]
    change gcd p.fst (normalize p.snd) = 1
    rw [← Int.abs_eq_normalize, ← Int.coe_gcd, Int.gcd, Int.natAbs_abs, ← Int.gcd, p.coprime]; rfl
  have hcast : (((↑) : ℤ → ℚ) ∘ x) = ![(p.fst : ℚ), (p.snd : ℚ)] := by
    funext i; fin_cases i <;> rfl
  have hne : ![(p.fst : ℚ), (p.snd : ℚ)] ≠ 0 := fun h0 ↦ by
    rcases coprimeIntPair_ne_zero p with h | h
    · exact h (Int.cast_eq_zero.mp (congrFun h0 0))
    · exact h (Int.cast_eq_zero.mp (congrFun h0 1))
  rw [p1ArakelovHeight_def, TauCeti.arakelovLogHeight_eq_log_arakelovMulHeight,
    TauCeti.arakelovMulHeight_of_ne_zero hne, Module.finrank_self ℚ, pow_one, ← hcast,
    TauCeti.height2_intCast_eq_sqrt_of_gcd_eq_one hx_gcd]
  simp [x, Fin.sum_univ_two]
/-- Sharp bounds comparing the Arakelov (Fubini–Study) height and the Weil height on `ℙ¹(ℚ)`. -/
theorem p1ArakelovHeight_sub_weilHeight_bounds (p : CoprimeIntPair) :
    0 ≤ p1ArakelovHeight p - p1WeilHeight p ∧
      p1ArakelovHeight p - p1WeilHeight p ≤ Real.log 2 / 2 := by
  rw [p1ArakelovHeight_eq_log_sqrt, p1WeilHeight_def]
  have hM : (0 : ℝ) < max |(p.fst : ℝ)| |(p.snd : ℝ)| :=
    lt_of_lt_of_le zero_lt_one (coprimeIntPair_one_le_max_abs p)
  have hsq_pos : (0 : ℝ) < (p.fst : ℝ) ^ 2 + (p.snd : ℝ) ^ 2 := by
    rcases coprimeIntPair_ne_zero p with h | h
    · have : (p.fst : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h; positivity
    · have : (p.snd : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h; positivity
  have hM_le : max |(p.fst : ℝ)| |(p.snd : ℝ)| ≤
      Real.sqrt ((p.fst : ℝ) ^ 2 + (p.snd : ℝ) ^ 2) := by
    calc max |(p.fst : ℝ)| |(p.snd : ℝ)| = Real.sqrt ((max |(p.fst : ℝ)| |(p.snd : ℝ)|) ^ 2) :=
          (Real.sqrt_sq hM.le).symm
      _ ≤ Real.sqrt ((p.fst : ℝ) ^ 2 + (p.snd : ℝ) ^ 2) := Real.sqrt_le_sqrt (by
          rcases le_total |(p.fst : ℝ)| |(p.snd : ℝ)| with h | h
          · rw [max_eq_right h, sq_abs]; nlinarith [sq_nonneg (p.fst : ℝ)]
          · rw [max_eq_left h, sq_abs]; nlinarith [sq_nonneg (p.snd : ℝ)])
  have hle_sqrt2 : Real.sqrt ((p.fst : ℝ) ^ 2 + (p.snd : ℝ) ^ 2) ≤
      Real.sqrt 2 * max |(p.fst : ℝ)| |(p.snd : ℝ)| := by
    rw [← Real.sqrt_sq hM.le, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    refine Real.sqrt_le_sqrt ?_
    have ha : (p.fst : ℝ) ^ 2 ≤ (max |(p.fst : ℝ)| |(p.snd : ℝ)|) ^ 2 := by
      rw [← sq_abs (p.fst : ℝ)]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
    have hb : (p.snd : ℝ) ^ 2 ≤ (max |(p.fst : ℝ)| |(p.snd : ℝ)|) ^ 2 := by
      rw [← sq_abs (p.snd : ℝ)]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
    linarith
  constructor
  · linarith [Real.log_le_log hM hM_le]
  · have hlog := Real.log_le_log (Real.sqrt_pos.mpr hsq_pos) hle_sqrt2
    rw [Real.log_mul (Real.sqrt_pos.mpr (by norm_num)).ne' hM.ne',
      show Real.log (Real.sqrt 2) = Real.log 2 / 2 by rw [Real.log_sqrt (by norm_num)]] at hlog
    linarith
private theorem p1WeilHeight_coprimeSq (p : CoprimeIntPair) :
    p1WeilHeight (coprimeSq p) = 2 * p1WeilHeight p := by
  rw [p1WeilHeight_def, p1WeilHeight_def, coprimeSq_fst, coprimeSq_snd]
  have hmax : max |((p.fst ^ 2 : ℤ) : ℝ)| |((p.snd ^ 2 : ℤ) : ℝ)| =
      (max |(p.fst : ℝ)| |(p.snd : ℝ)|) ^ 2 := by
    push_cast; rw [abs_pow, abs_pow]
    rcases le_total |(p.fst : ℝ)| |(p.snd : ℝ)| with h | h
    · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ (abs_nonneg _) h 2)]
    · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ (abs_nonneg _) h 2)]
  rw [hmax, Real.log_pow]; norm_num
/-- **Canonical Dynamical Height of Squaring on `ℙ¹(ℚ)`**: the Call–Silverman–Tate canonical height
built from `TauCeti.arakelovLogHeight` equals the logarithmic Weil height. -/
theorem canonicalHeight_p1ArakelovHeight_eq_weil (p : CoprimeIntPair) :
    canonicalHeight coprimeSq 2 p1ArakelovHeight p = p1WeilHeight p := by
  symm
  refine canonicalHeight_unique (by norm_num : (1 : ℝ) < 2) p1WeilHeight_coprimeSq
    (B := Real.log 2 / 2) (fun q ↦ ?_) p
  have hb := p1ArakelovHeight_sub_weilHeight_bounds q
  rw [abs_sub_comm, abs_of_nonneg hb.1]; exact hb.2
/-- **Exact Classification of Preperiodic Points for Squaring on `ℙ¹(ℚ)`**: a rational point is
preperiodic for `[a : b] ↦ [a² : b²]` iff its canonical height vanishes iff it is one of
`[±1 : 0]`, `[0 : ±1]`, or `[±1 : ±1]`. -/
theorem p1Rat_squaring_preperiodic_iff (p : CoprimeIntPair) :
    (IsPreperiodic coprimeSq p ↔ canonicalHeight coprimeSq 2 p1ArakelovHeight p = 0) ∧
      (canonicalHeight coprimeSq 2 p1ArakelovHeight p = 0 ↔
        (|p.fst| = 1 ∧ p.snd = 0) ∨ (p.fst = 0 ∧ |p.snd| = 1) ∨ (|p.fst| = 1 ∧ |p.snd| = 1)) := by
  have hbound : ∀ q : CoprimeIntPair,
      |p1ArakelovHeight (coprimeSq q) - 2 * p1ArakelovHeight q| ≤ Real.log 2 := fun q ↦ by
    have hb1 := p1ArakelovHeight_sub_weilHeight_bounds (coprimeSq q)
    have hb2 := p1ArakelovHeight_sub_weilHeight_bounds q
    have hw := p1WeilHeight_coprimeSq q
    rw [abs_le]; constructor <;> linarith
  have hnorth : ∀ B : ℝ, {q : CoprimeIntPair | p1ArakelovHeight q ≤ B}.Finite := fun B ↦ by
    let N : ℤ := ⌈Real.exp B⌉
    have hprod : ((Set.Icc (-N) N) ×ˢ (Set.Icc (-N) N) : Set (ℤ × ℤ)).Finite :=
      (Set.finite_Icc (-N) N).prod (Set.finite_Icc (-N) N)
    have hinj : Function.Injective (fun q : CoprimeIntPair ↦ (q.fst, q.snd)) :=
      fun _ _ h ↦ CoprimeIntPair.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2
    refine (hprod.preimage hinj.injOn).subset fun q hq ↦ ?_
    have hq' : p1ArakelovHeight q ≤ B := hq
    have hW : p1WeilHeight q ≤ B := by linarith [(p1ArakelovHeight_sub_weilHeight_bounds q).1]
    have hMpos : (0 : ℝ) < max |(q.fst : ℝ)| |(q.snd : ℝ)| :=
      lt_of_lt_of_le zero_lt_one (coprimeIntPair_one_le_max_abs q)
    have hMle : max |(q.fst : ℝ)| |(q.snd : ℝ)| ≤ (N : ℝ) :=
      ((Real.log_le_iff_le_exp hMpos).mp hW).trans (Int.le_ceil _)
    have h1 := abs_le.mp ((le_max_left _ _).trans hMle)
    have h2 := abs_le.mp ((le_max_right _ _).trans hMle)
    exact ⟨⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩,
      ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩⟩
  refine ⟨isPreperiodic_iff_canonicalHeight_eq_zero (by norm_num : (1 : ℝ) < 2) hbound hnorth p, ?_⟩
  rw [canonicalHeight_p1ArakelovHeight_eq_weil, p1WeilHeight_def]
  have hM1 : (1 : ℝ) ≤ max |(p.fst : ℝ)| |(p.snd : ℝ)| := coprimeIntPair_one_le_max_abs p
  have hMpos : (0 : ℝ) < max |(p.fst : ℝ)| |(p.snd : ℝ)| := lt_of_lt_of_le zero_lt_one hM1
  rw [Real.log_eq_zero]
  simp only [hMpos.ne', (by linarith : max |(p.fst : ℝ)| |(p.snd : ℝ)| ≠ -1), false_or, or_false]
  constructor
  · intro heq
    have ha1 := abs_le.mp (by exact_mod_cast (heq ▸ le_max_left _ _ : |(p.fst : ℝ)| ≤ 1) :
      |p.fst| ≤ 1)
    have hb1 := abs_le.mp (by exact_mod_cast (heq ▸ le_max_right _ _ : |(p.snd : ℝ)| ≤ 1) :
      |p.snd| ≤ 1)
    have := coprimeIntPair_ne_zero p
    rcases (by omega : p.fst = -1 ∨ p.fst = 0 ∨ p.fst = 1) with h1 | h1 | h1 <;>
      rcases (by omega : p.snd = -1 ∨ p.snd = 0 ∨ p.snd = 1) with h2 | h2 | h2 <;>
      simp_all
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have h1' : |(p.fst : ℝ)| = 1 := by exact_mod_cast h1
      simp [h1', h2]
    · have h2' : |(p.snd : ℝ)| = 1 := by exact_mod_cast h2
      simp [h1, h2']
    · have h1' : |(p.fst : ℝ)| = 1 := by exact_mod_cast h1
      have h2' : |(p.snd : ℝ)| = 1 := by exact_mod_cast h2
      simp [h1', h2']

end P1CanonicalMetricWitness

/-! ### Section 3: Explicit Compact Box in `Pic_hat(ℙ¹_ℤ × ℙ¹_ℤ)_ℝ` with Sharp Modulus `18 M²` -/

section P1ProdP1Witness
/-- Nonnegative orthant pseudo-effective (and nef) cone in `Pic_hat(ℙ¹_ℤ × ℙ¹_ℤ)_ℝ ≅ ℝ³`. -/
def p1ProdP1PsefCone : PointedCone ℝ (Fin 3 → ℝ) where
  carrier := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2}
  add_mem' hx hy := ⟨add_nonneg hx.1 hy.1, add_nonneg hx.2.1 hy.2.1, add_nonneg hx.2.2 hy.2.2⟩
  zero_mem' := ⟨le_rfl, le_rfl, le_rfl⟩
  smul_mem' c _ hx := ⟨mul_nonneg c.2 hx.1, mul_nonneg c.2 hx.2.1, mul_nonneg c.2 hx.2.2⟩
/-- Membership characterization for `p1ProdP1PsefCone`. -/
@[simp, grind =] theorem mem_p1ProdP1PsefCone (x : Fin 3 → ℝ) :
    x ∈ p1ProdP1PsefCone ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 := Iff.rfl
/-- Ample interior class `![1, 1, 1]` in `Pic_hat(ℙ¹_ℤ × ℙ¹_ℤ)_ℝ ≅ ℝ³`. -/
def p1ProdP1Ample : Fin 3 → ℝ := ![1, 1, 1]
/-- Coordinate evaluation for `p1ProdP1Ample`. -/
@[simp, grind =] theorem p1ProdP1Ample_apply (i : Fin 3) : p1ProdP1Ample i = 1 := by
  fin_cases i <;> rfl
private lemma perm3_slot_trichotomy (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    (σ 0 = i ∧ σ 1 ≠ i ∧ σ 2 ≠ i) ∨ (σ 1 = i ∧ σ 0 ≠ i ∧ σ 2 ≠ i) ∨
      (σ 2 = i ∧ σ 0 ≠ i ∧ σ 1 ≠ i) := by
  have hinv : σ (σ.symm i) = i := σ.apply_symm_apply i
  generalize hj : σ.symm i = j; rw [hj] at hinv
  fin_cases j
  · exact Or.inl ⟨hinv, fun h ↦ absurd (σ.injective (h.trans hinv.symm)) (by decide),
      fun h ↦ absurd (σ.injective (h.trans hinv.symm)) (by decide)⟩
  · exact Or.inr (Or.inl ⟨hinv, fun h ↦ absurd (σ.injective (h.trans hinv.symm)) (by decide),
      fun h ↦ absurd (σ.injective (h.trans hinv.symm)) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨hinv, fun h ↦ absurd (σ.injective (h.trans hinv.symm)) (by decide),
      fun h ↦ absurd (σ.injective (h.trans hinv.symm)) (by decide)⟩)
/-- Symmetric continuous trilinear arithmetic intersection form on `Pic_hat(ℙ¹_ℤ × ℙ¹_ℤ)_ℝ ≅ ℝ³`. -/
noncomputable def p1ProdP1ArithInt :
    ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ Fin 3 → ℝ) ℝ :=
  MultilinearMap.mkContinuous
    { toFun := fun v ↦ ∑ σ : Equiv.Perm (Fin 3), v (σ 0) 0 * v (σ 1) 1 * v (σ 2) 2,
      map_update_add' := fun v i x y ↦ by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rcases perm3_slot_trichotomy σ i with ⟨h0, h1, h2⟩ | ⟨h1, h0, h2⟩ | ⟨h2, h0, h1⟩
        · simp only [h0, Function.update_self, Function.update_of_ne h1, Function.update_of_ne h2,
            Pi.add_apply]; ring
        · simp only [h1, Function.update_self, Function.update_of_ne h0, Function.update_of_ne h2,
            Pi.add_apply]; ring
        · simp only [h2, Function.update_self, Function.update_of_ne h0, Function.update_of_ne h1,
            Pi.add_apply]; ring,
      map_update_smul' := fun v i c x ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rcases perm3_slot_trichotomy σ i with ⟨h0, h1, h2⟩ | ⟨h1, h0, h2⟩ | ⟨h2, h0, h1⟩
        · simp only [h0, Function.update_self, Function.update_of_ne h1, Function.update_of_ne h2,
            Pi.smul_apply, smul_eq_mul]; ring
        · simp only [h1, Function.update_self, Function.update_of_ne h0, Function.update_of_ne h2,
            Pi.smul_apply, smul_eq_mul]; ring
        · simp only [h2, Function.update_self, Function.update_of_ne h0, Function.update_of_ne h1,
            Pi.smul_apply, smul_eq_mul]; ring }
    6 fun v ↦ by
      simp only [MultilinearMap.coe_mk, Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ σ : Equiv.Perm (Fin 3),
          |v (σ 0) 0 * v (σ 1) 1 * v (σ 2) 2| ≤ ∏ i : Fin 3, ‖v i‖ := fun σ ↦ by
        rw [abs_mul, abs_mul, ← Equiv.prod_comp σ (fun i ↦ ‖v i‖), Fin.prod_univ_three]
        exact mul_le_mul (mul_le_mul
          (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (v (σ 0)) 0)
          (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (v (σ 1)) 1)
          (abs_nonneg _) (norm_nonneg _))
          (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (v (σ 2)) 2)
          (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      calc ∑ σ : Equiv.Perm (Fin 3), |v (σ 0) 0 * v (σ 1) 1 * v (σ 2) 2|
          ≤ ∑ _σ : Equiv.Perm (Fin 3), ∏ i : Fin 3, ‖v i‖ := Finset.sum_le_sum fun σ _ ↦ hterm σ
        _ = 6 * ∏ i : Fin 3, ‖v i‖ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; norm_num
/-- Pointwise evaluation of `p1ProdP1ArithInt`. -/
@[simp, grind =] theorem p1ProdP1ArithInt_apply (v : Fin 3 → Fin 3 → ℝ) :
    p1ProdP1ArithInt v = ∑ σ : Equiv.Perm (Fin 3), v (σ 0) 0 * v (σ 1) 1 * v (σ 2) 2 := by rfl
/-- Diagonal self-intersection formula `p1ProdP1ArithInt (fun _ ↦ β) = 6 * β 0 * β 1 * β 2`. -/
theorem p1ProdP1ArithInt_diag (β : Fin 3 → ℝ) :
    p1ProdP1ArithInt (fun _ ↦ β) = 6 * β 0 * β 1 * β 2 := by
  rw [p1ProdP1ArithInt_apply, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]; norm_num; ring
private theorem p1ProdP1ArithInt_update_zero (β γ : Fin 3 → ℝ) :
    p1ProdP1ArithInt (Function.update (fun _ ↦ β) 0 γ) =
      2 * (γ 0 * β 1 * β 2 + β 0 * γ 1 * β 2 + β 0 * β 1 * γ 2) := by
  rw [p1ProdP1ArithInt_apply]
  let f : Fin 3 → ℝ := ![γ 0 * β 1 * β 2, β 0 * γ 1 * β 2, β 0 * β 1 * γ 2]
  have hpart : ∀ j : Fin 3,
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) ↦ σ j = 0),
        Function.update (fun _ ↦ β) 0 γ (σ 0) 0 * Function.update (fun _ ↦ β) 0 γ (σ 1) 1 *
          Function.update (fun _ ↦ β) 0 γ (σ 2) 2 = 2 * f j := fun j ↦ by
    have hcard : (Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) ↦ σ j = 0)).card = 2 := by
      fin_cases j <;> decide
    have hcongr : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) ↦ σ j = 0),
        Function.update (fun _ ↦ β) 0 γ (σ 0) 0 * Function.update (fun _ ↦ β) 0 γ (σ 1) 1 *
          Function.update (fun _ ↦ β) 0 γ (σ 2) 2 = f j := fun σ hσ ↦ by
      have hj : σ j = 0 := (Finset.mem_filter.mp hσ).2
      fin_cases j <;> dsimp at hj ⊢
      · simp [f, hj, Function.update_of_ne
          (fun h ↦ absurd (σ.injective (h.trans hj.symm)) (by decide) : σ 1 ≠ 0),
          Function.update_of_ne
          (fun h ↦ absurd (σ.injective (h.trans hj.symm)) (by decide) : σ 2 ≠ 0)]
      · simp [f, hj, Function.update_of_ne
          (fun h ↦ absurd (σ.injective (h.trans hj.symm)) (by decide) : σ 0 ≠ 0),
          Function.update_of_ne
          (fun h ↦ absurd (σ.injective (h.trans hj.symm)) (by decide) : σ 2 ≠ 0)]
      · simp [f, hj, Function.update_of_ne
          (fun h ↦ absurd (σ.injective (h.trans hj.symm)) (by decide) : σ 0 ≠ 0),
          Function.update_of_ne
          (fun h ↦ absurd (σ.injective (h.trans hj.symm)) (by decide) : σ 1 ≠ 0)]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hcard, nsmul_eq_mul]; norm_num
  have hfib : (Finset.univ : Finset (Equiv.Perm (Fin 3))) = Finset.univ.biUnion
      (fun j : Fin 3 ↦ Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) ↦ σ j = 0)) := by
    ext σ; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
    exact ⟨σ.symm 0, σ.apply_symm_apply 0⟩
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin 3)) : Set (Fin 3))
      (fun j : Fin 3 ↦ Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) ↦ σ j = 0)) :=
    fun _ _ _ _ hij ↦ Finset.disjoint_filter.mpr fun σ _ hi hj ↦
      hij (σ.injective (hi.trans hj.symm))
  conv_lhs => rw [hfib]
  rw [Finset.sum_biUnion hdisj, Fin.sum_univ_three, hpart 0, hpart 1, hpart 2]; simp [f]; ring
/-- **Real Arithmetic Picard Cone Verification for `ℙ¹_ℤ × ℙ¹_ℤ`**: satisfies all axioms of
`IsRealArithmeticPicardCone` in degree `3`, including the Yuan–Siu bigness inequality. -/
theorem isRealArithmeticPicardCone_p1ProdP1 :
    IsRealArithmeticPicardCone 3 p1ProdP1PsefCone p1ProdP1PsefCone
      p1ProdP1Ample p1ProdP1ArithInt := by
  rw [isRealArithmeticPicardCone_iff]
  refine ⟨by norm_num, ?_, ?_, le_rfl, ⟨by norm_num, by norm_num, by norm_num⟩, ?_, ?_, ?_, ?_⟩
  · exact (isClosed_le continuous_const (continuous_apply 0)).inter
      ((isClosed_le continuous_const (continuous_apply 1)).inter
        (isClosed_le continuous_const (continuous_apply 2)))
  · rw [isSalientCone_iff]; intro x hx hneg
    rw [mem_p1ProdP1PsefCone] at hx hneg; simp only [Pi.neg_apply] at hneg
    ext i; fin_cases i <;> simp <;> linarith
  · refine interior_maximal
      (show {x : Fin 3 → ℝ | 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2} ⊆ (p1ProdP1PsefCone : Set (Fin 3 → ℝ))
        from fun _ hx ↦ ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩)
      ((isOpen_lt continuous_const (continuous_apply 0)).inter
        ((isOpen_lt continuous_const (continuous_apply 1)).inter
          (isOpen_lt continuous_const (continuous_apply 2))))
      ⟨by norm_num, by norm_num, by norm_num⟩
  · intro τ v; simp only [p1ProdP1ArithInt_apply, Function.comp_apply]
    refine Finset.sum_nbij' (fun σ ↦ τ * σ) (fun σ ↦ τ⁻¹ * σ)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
      (fun σ _ ↦ by simp) (fun σ _ ↦ by simp) fun _ _ ↦ rfl
  · intro v hv0 hv; rw [p1ProdP1ArithInt_apply]
    have hall : ∀ i : Fin 3, v i ∈ p1ProdP1PsefCone := fun i ↦
      if hi : i = 0 then hi ▸ hv0 else hv i hi
    exact Finset.sum_nonneg fun σ _ ↦
      mul_nonneg (mul_nonneg (hall (σ 0)).1 (hall (σ 1)).2.1) (hall (σ 2)).2.2
  · intro β γ hβ hγ hpos
    change 0 < p1ProdP1ArithInt (fun _ ↦ β) -
      (3 : ℝ) * p1ProdP1ArithInt (Function.update (fun _ ↦ β) 0 γ) at hpos
    rw [p1ProdP1ArithInt_diag, p1ProdP1ArithInt_update_zero] at hpos
    have ha : 0 ≤ β 0 := hβ.1; have hb : 0 ≤ β 1 := hβ.2.1; have hc : 0 ≤ β 2 := hβ.2.2
    have hga : 0 ≤ γ 0 := hγ.1; have hgb : 0 ≤ γ 1 := hγ.2.1; have hgc : 0 ≤ γ 2 := hγ.2.2
    have hba : γ 0 ≤ β 0 := by
      by_contra hlt; push Not at hlt
      have h1 : (β 0 - γ 0) * (β 1 * β 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlt.le) (mul_nonneg hb hc)
      have h2 : 0 ≤ β 0 * γ 1 * β 2 + β 0 * β 1 * γ 2 := by positivity
      linarith
    have hbb : γ 1 ≤ β 1 := by
      by_contra hlt; push Not at hlt
      have h1 : (β 1 - γ 1) * (β 0 * β 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlt.le) (mul_nonneg ha hc)
      have h2 : 0 ≤ γ 0 * β 1 * β 2 + β 0 * β 1 * γ 2 := by positivity
      linarith
    have hbc : γ 2 ≤ β 2 := by
      by_contra hlt; push Not at hlt
      have h1 : (β 2 - γ 2) * (β 0 * β 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlt.le) (mul_nonneg ha hb)
      have h2 : 0 ≤ γ 0 * β 1 * β 2 + β 0 * γ 1 * β 2 := by positivity
      linarith
    refine ⟨β - γ, ⟨sub_nonneg.mpr hba, sub_nonneg.mpr hbb, sub_nonneg.mpr hbc⟩,
      by simp [p1ProdP1PsefCone], ?_⟩
    change p1ProdP1ArithInt (fun _ ↦ β) -
        (3 : ℝ) * p1ProdP1ArithInt (Function.update (fun _ ↦ β) 0 γ) ≤
      p1ProdP1ArithInt (fun _ ↦ β - γ)
    rw [p1ProdP1ArithInt_diag, p1ProdP1ArithInt_diag, p1ProdP1ArithInt_update_zero]
    simp only [Pi.sub_apply]
    have :
        6 * (β 0 - γ 0) * (β 1 - γ 1) * (β 2 - γ 2) -
          (6 * β 0 * β 1 * β 2 -
            (3 : ℝ) * (2 * (γ 0 * β 1 * β 2 + β 0 * γ 1 * β 2 + β 0 * β 1 * γ 2))) =
        6 * (γ 0 * γ 1 * (β 2 - γ 2) + γ 0 * β 1 * γ 2 + β 0 * γ 1 * γ 2) := by ring
    have hnn : 0 ≤ 6 * (γ 0 * γ 1 * (β 2 - γ 2) + γ 0 * β 1 * γ 2 + β 0 * γ 1 * γ 2) := by
      have : 0 ≤ β 2 - γ 2 := sub_nonneg.mpr hbc; positivity
    linarith
/-- Explicit formula for `fujitaArakelovVol` on `Pic_hat(ℙ¹_ℤ × ℙ¹_ℤ)_ℝ ≅ ℝ³`. -/
theorem fujitaArakelovVol_p1ProdP1_eq (ξ : Fin 3 → ℝ) :
    fujitaArakelovVol p1ProdP1PsefCone p1ProdP1PsefCone p1ProdP1ArithInt ξ =
      6 * max (ξ 0) 0 * max (ξ 1) 0 * max (ξ 2) 0 := by
  by_cases hξ : ξ ∈ p1ProdP1PsefCone
  · rw [fujitaArakelovVol_eq_arithInt_of_mem_nefCone isRealArithmeticPicardCone_p1ProdP1 hξ,
      p1ProdP1ArithInt_diag, max_eq_left hξ.1, max_eq_left hξ.2.1, max_eq_left hξ.2.2]
  · rw [fujitaArakelovVol_eq_zero_of_notMem_psefCone isRealArithmeticPicardCone_p1ProdP1 hξ]
    rw [mem_p1ProdP1PsefCone] at hξ; push Not at hξ
    by_cases h0 : 0 ≤ ξ 0
    · by_cases h1 : 0 ≤ ξ 1
      · rw [max_eq_right (hξ h0 h1).le]; ring
      · rw [max_eq_right (le_of_not_ge h1)]; ring
    · rw [max_eq_right (le_of_not_ge h0)]; ring
/-- Piecewise formula for `fujitaArakelovVol` on `Pic_hat(ℙ¹_ℤ × ℙ¹_ℤ)_ℝ ≅ ℝ³`. -/
theorem fujitaArakelovVol_p1ProdP1_eq_ite (ξ : Fin 3 → ℝ) :
    fujitaArakelovVol p1ProdP1PsefCone p1ProdP1PsefCone p1ProdP1ArithInt ξ =
      if 0 ≤ ξ 0 ∧ 0 ≤ ξ 1 ∧ 0 ≤ ξ 2 then 6 * ξ 0 * ξ 1 * ξ 2 else 0 := by
  rw [fujitaArakelovVol_p1ProdP1_eq]
  split_ifs with h
  · rw [max_eq_left h.1, max_eq_left h.2.1, max_eq_left h.2.2]
  · push Not at h
    by_cases h0 : 0 ≤ ξ 0
    · by_cases h1 : 0 ≤ ξ 1
      · rw [max_eq_right (h h0 h1).le]; ring
      · rw [max_eq_right (le_of_not_ge h1)]; ring
    · rw [max_eq_right (le_of_not_ge h0)]; ring
/-- Explicit compact box `[-1, M]³ ⊆ Pic_hat(ℙ¹_ℤ × ℙ¹_ℤ)_ℝ`. -/
def p1ProdP1CompactBox (M : ℝ) : Set (Fin 3 → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Icc (-1) M
/-- Definitional unfolding of `p1ProdP1CompactBox`. -/
theorem p1ProdP1CompactBox_def (M : ℝ) :
    p1ProdP1CompactBox M = Set.pi Set.univ fun _ ↦ Set.Icc (-1) M := by rfl
/-- Membership characterization for `p1ProdP1CompactBox`. -/
@[simp, grind =] theorem mem_p1ProdP1CompactBox (M : ℝ) (x : Fin 3 → ℝ) :
    x ∈ p1ProdP1CompactBox M ↔ ∀ i : Fin 3, -1 ≤ x i ∧ x i ≤ M := by
  simp only [p1ProdP1CompactBox_def, Set.mem_univ_pi, Set.mem_Icc]
/-- Compactness of `p1ProdP1CompactBox M` for every `M : ℝ`. -/
theorem isCompact_p1ProdP1CompactBox (M : ℝ) : IsCompact (p1ProdP1CompactBox M) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc
/-- For `0 < M`, `p1ProdP1CompactBox M` straddles the big cone (`![M, M, M]` with volume
`6 M³ > 0`), the pseudo-effective frontier (`![M, M, 0]` with volume `0`), and the exterior
(`![-1, M, M]` with volume `0`). -/
theorem p1ProdP1CompactBox_straddles_boundary {M : ℝ} (hM : 0 < M) :
    ((![M, M, M] : Fin 3 → ℝ) ∈ p1ProdP1CompactBox M ∧
      (![M, M, M] : Fin 3 → ℝ) ∈ interior (p1ProdP1PsefCone : Set (Fin 3 → ℝ)) ∧
      fujitaArakelovVol p1ProdP1PsefCone p1ProdP1PsefCone p1ProdP1ArithInt ![M, M, M] = 6 * M ^ 3 ∧
      0 < 6 * M ^ 3) ∧
    ((![M, M, 0] : Fin 3 → ℝ) ∈ p1ProdP1CompactBox M ∧
      (![M, M, 0] : Fin 3 → ℝ) ∈ frontier (p1ProdP1PsefCone : Set (Fin 3 → ℝ)) ∧
      fujitaArakelovVol p1ProdP1PsefCone p1ProdP1PsefCone p1ProdP1ArithInt ![M, M, 0] = 0) ∧
    ((![-1, M, M] : Fin 3 → ℝ) ∈ p1ProdP1CompactBox M ∧
      (![-1, M, M] : Fin 3 → ℝ) ∉ (p1ProdP1PsefCone : Set (Fin 3 → ℝ)) ∧
      fujitaArakelovVol p1ProdP1PsefCone p1ProdP1PsefCone p1ProdP1ArithInt ![-1, M, M] = 0) := by
  refine ⟨⟨?_, ?_, ?_, by positivity⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [mem_p1ProdP1CompactBox]; intro i; fin_cases i <;> simp <;> linarith
  · exact interior_maximal
      (show {x : Fin 3 → ℝ | 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2} ⊆ (p1ProdP1PsefCone : Set (Fin 3 → ℝ))
        from fun _ hx ↦ ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩)
      ((isOpen_lt continuous_const (continuous_apply 0)).inter
        ((isOpen_lt continuous_const (continuous_apply 1)).inter
          (isOpen_lt continuous_const (continuous_apply 2))))
      ⟨hM, hM, hM⟩
  · rw [fujitaArakelovVol_p1ProdP1_eq]; simp [max_eq_left hM.le]; ring
  · rw [mem_p1ProdP1CompactBox]; intro i; fin_cases i <;> simp <;> linarith
  · refine ⟨subset_closure (by simp [p1ProdP1PsefCone, hM.le]), fun hint ↦ ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    have hmem : (![M, M, -(ε / 2)] : Fin 3 → ℝ) ∈ Metric.ball (![M, M, 0] : Fin 3 → ℝ) ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro i; fin_cases i
      · simpa using hε
      · simpa using hε
      · simp [abs_of_pos hε]; linarith
    have hcone := hball hmem
    simp only [SetLike.mem_coe, mem_p1ProdP1PsefCone, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at hcone; linarith
  · rw [fujitaArakelovVol_p1ProdP1_eq]; simp
  · rw [mem_p1ProdP1CompactBox]; intro i; fin_cases i <;> simp <;> linarith
  · simp [p1ProdP1PsefCone]
  · rw [fujitaArakelovVol_p1ProdP1_eq]; simp
/-- **Explicit Uniform Lipschitz Modulus `18 M²` Across the Boundary**: on `[-1, M]³`,
`fujitaArakelovVol` is Lipschitz with constant `18 * M ^ 2`. -/
theorem lipschitzOnWith_fujitaArakelovVol_p1ProdP1CompactBox (M : ℝ≥0) :
    LipschitzOnWith (18 * M ^ 2)
      (fujitaArakelovVol p1ProdP1PsefCone p1ProdP1PsefCone p1ProdP1ArithInt)
      (p1ProdP1CompactBox (M : ℝ)) := by
  rw [lipschitzOnWith_iff_dist_le_mul]; intro x hx y hy
  rw [fujitaArakelovVol_p1ProdP1_eq, fujitaArakelovVol_p1ProdP1_eq, Real.dist_eq]
  let a : Fin 3 → ℝ := fun i ↦ max (x i) 0
  let b : Fin 3 → ℝ := fun i ↦ max (y i) 0
  have ha : ∀ i : Fin 3, 0 ≤ a i ∧ a i ≤ (M : ℝ) := fun i ↦
    ⟨le_max_right _ _, max_le (hx i (Set.mem_univ _)).2 M.2⟩
  have hb : ∀ i : Fin 3, 0 ≤ b i ∧ b i ≤ (M : ℝ) := fun i ↦
    ⟨le_max_right _ _, max_le (hy i (Set.mem_univ _)).2 M.2⟩
  have hmax_lip : ∀ u v : ℝ, |max u 0 - max v 0| ≤ |u - v| := fun u v ↦ by
    rw [abs_le]; constructor
    · rcases le_total v 0 with hv | hv
      · rw [max_eq_right hv]; linarith [le_max_right u 0, abs_nonneg (u - v)]
      · rw [max_eq_left hv]; linarith [le_max_left u 0, neg_abs_le (u - v)]
    · rcases le_total u 0 with hu | hu
      · rw [max_eq_right hu]; linarith [le_max_right v 0, abs_nonneg (u - v)]
      · rw [max_eq_left hu]; linarith [le_max_left v 0, le_abs_self (u - v)]
  have hd : ∀ i : Fin 3, |a i - b i| ≤ dist x y := fun i ↦
    (hmax_lip (x i) (y i)).trans (by simpa only [Real.dist_eq] using dist_le_pi_dist x y i)
  have htele : 6 * a 0 * a 1 * a 2 - 6 * b 0 * b 1 * b 2 =
      6 * ((a 0 - b 0) * a 1 * a 2 + b 0 * (a 1 - b 1) * a 2 + b 0 * b 1 * (a 2 - b 2)) := by ring
  have hM : (0 : ℝ) ≤ (M : ℝ) := M.2
  have h1 : |(a 0 - b 0) * a 1 * a 2| ≤ (M : ℝ) ^ 2 * dist x y := by
    rw [abs_mul, abs_mul, abs_of_nonneg (ha 1).1, abs_of_nonneg (ha 2).1]
    have := mul_le_mul (mul_le_mul (hd 0) (ha 1).2 (ha 1).1 dist_nonneg) (ha 2).2 (ha 2).1
      (by positivity)
    linarith
  have h2 : |b 0 * (a 1 - b 1) * a 2| ≤ (M : ℝ) ^ 2 * dist x y := by
    rw [abs_mul, abs_mul, abs_of_nonneg (hb 0).1, abs_of_nonneg (ha 2).1]
    have := mul_le_mul (mul_le_mul (hb 0).2 (hd 1) (abs_nonneg _) hM) (ha 2).2 (ha 2).1
      (by positivity)
    linarith
  have h3 : |b 0 * b 1 * (a 2 - b 2)| ≤ (M : ℝ) ^ 2 * dist x y := by
    rw [abs_mul, abs_mul, abs_of_nonneg (hb 0).1, abs_of_nonneg (hb 1).1]
    have := mul_le_mul (mul_le_mul (hb 0).2 (hb 1).2 (hb 1).1 hM) (hd 2) (abs_nonneg _)
      (by positivity)
    linarith
  change |6 * a 0 * a 1 * a 2 - 6 * b 0 * b 1 * b 2| ≤ ((18 * M ^ 2 : ℝ≥0) : ℝ) * dist x y
  rw [htele, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]; push_cast
  have htri1 := abs_add_le ((a 0 - b 0) * a 1 * a 2 + b 0 * (a 1 - b 1) * a 2)
    (b 0 * b 1 * (a 2 - b 2))
  have htri2 := abs_add_le ((a 0 - b 0) * a 1 * a 2) (b 0 * (a 1 - b 1) * a 2)
  linarith
/-- Explicit specialization on `[-1, 2]³` with sharp Lipschitz constant `72`. -/
theorem lipschitzOnWith_fujitaArakelovVol_p1ProdP1CompactBox_two :
    LipschitzOnWith (72 : ℝ≥0)
      (fujitaArakelovVol p1ProdP1PsefCone p1ProdP1PsefCone p1ProdP1ArithInt)
      (p1ProdP1CompactBox 2) := by
  simpa only [show (18 : ℝ≥0) * (2 : ℝ≥0) ^ 2 = 72 by norm_num, NNReal.coe_ofNat] using
    lipschitzOnWith_fujitaArakelovVol_p1ProdP1CompactBox 2
/-- **Sharpness of the Lipschitz Modulus `18 M²`**: any Lipschitz constant `L` for
`fujitaArakelovVol` on `p1ProdP1CompactBox M` (`M > 0`) satisfies `18 * M ^ 2 ≤ L`. -/
theorem p1ProdP1CompactBox_lipschitz_sharp {M : ℝ≥0} (hM : 0 < M) {L : ℝ≥0}
    (hL : LipschitzOnWith L
      (fujitaArakelovVol p1ProdP1PsefCone p1ProdP1PsefCone p1ProdP1ArithInt)
      (p1ProdP1CompactBox (M : ℝ))) :
    18 * M ^ 2 ≤ L := by
  by_contra hlt; push Not at hlt
  have hMpos : (0 : ℝ) < (M : ℝ) := hM
  have hgap : (0 : ℝ) < 18 * (M : ℝ) ^ 2 - (L : ℝ) := by
    have : (L : ℝ) < ((18 * M ^ 2 : ℝ≥0) : ℝ) := hlt; push_cast at this; linarith
  let t : ℝ := min (M : ℝ) ((18 * (M : ℝ) ^ 2 - (L : ℝ)) / (36 * (M : ℝ)))
  have ht_pos : 0 < t := lt_min hMpos (div_pos hgap (by positivity))
  have ht_le_M : t ≤ (M : ℝ) := min_le_left _ _
  have ht_le_gap : 18 * (M : ℝ) * t ≤ (18 * (M : ℝ) ^ 2 - (L : ℝ)) / 2 := by
    have h1 : t ≤ (18 * (M : ℝ) ^ 2 - (L : ℝ)) / (36 * (M : ℝ)) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 18 * (M : ℝ))
    have h3 : 18 * (M : ℝ) * ((18 * (M : ℝ) ^ 2 - (L : ℝ)) / (36 * (M : ℝ))) =
        (18 * (M : ℝ) ^ 2 - (L : ℝ)) / 2 := by field_simp [hMpos.ne']; ring
    linarith
  let x : Fin 3 → ℝ := ![M, M, M]
  let y : Fin 3 → ℝ := ![(M : ℝ) - t, (M : ℝ) - t, (M : ℝ) - t]
  have hx : x ∈ p1ProdP1CompactBox (M : ℝ) := by
    rw [mem_p1ProdP1CompactBox]; intro i; fin_cases i <;> simp [x] <;> linarith
  have hy : y ∈ p1ProdP1CompactBox (M : ℝ) := by
    rw [mem_p1ProdP1CompactBox]; intro i; fin_cases i <;> (simp [y]; constructor <;> linarith)
  have hdist : dist x y = t := by
    refine le_antisymm ?_ ?_
    · rw [dist_pi_le_iff ht_pos.le]
      intro i; fin_cases i <;> simp [x, y, abs_of_pos ht_pos]
    · have h0 := dist_le_pi_dist x y 0
      simpa [x, y, abs_of_pos ht_pos] using h0
  have hineq := lipschitzOnWith_iff_dist_le_mul.mp hL x hx y hy
  rw [fujitaArakelovVol_p1ProdP1_eq, fujitaArakelovVol_p1ProdP1_eq, hdist, Real.dist_eq] at hineq
  have hvx : 6 * max (x 0) 0 * max (x 1) 0 * max (x 2) 0 = 6 * (M : ℝ) ^ 3 := by simp [x]; ring
  have hvy : 6 * max (y 0) 0 * max (y 1) 0 * max (y 2) 0 = 6 * ((M : ℝ) - t) ^ 3 := by
    simp [y, max_eq_left (sub_nonneg.mpr ht_le_M)]; ring
  rw [hvx, hvy] at hineq
  have hpoly : 6 * (M : ℝ) ^ 3 - 6 * ((M : ℝ) - t) ^ 3 =
      t * (18 * (M : ℝ) ^ 2 - 18 * (M : ℝ) * t + 6 * t ^ 2) := by ring
  have hge : t * (18 * (M : ℝ) ^ 2 - 18 * (M : ℝ) * t + 6 * t ^ 2) ≤ (L : ℝ) * t :=
    (le_abs_self _).trans (hpoly ▸ hineq)
  have hdiv : 18 * (M : ℝ) ^ 2 - 18 * (M : ℝ) * t + 6 * t ^ 2 ≤ (L : ℝ) := by nlinarith
  have hsq_pos : 0 < 6 * t ^ 2 := by positivity
  linarith

end P1ProdP1Witness

end PaperLib.AlgebraicGeometry.IntegrableAdelicPicardCone
