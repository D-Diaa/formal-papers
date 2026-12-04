module

public import PaperLib.Geometry.MeasureTheory.DivergenceMeasureField
public import PaperLib.Geometry.MeasureTheory.NormalFlowDecomposition.Basic
public import Mathlib.Analysis.ConstantSpeed
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Basic

import PaperLib.MeasureTheory.Geometric.FrostmanLemma
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.ConstantSpeed
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Covering.HausdorffDensity
import TauCeti.MeasureTheory.Function.MetricDerivative.Variation

/-!
# Curve Superpositions, Multiplicity, and Normal Flow Sharpness

This module develops under standard Lean axioms the curve-measure and multiplicity machinery
underlying Smirnov's acyclic decomposition of normal $1$-currents and Šilhavý's divergence-measure
structure theorem:

1. **Simple/constant Lipschitz unit-interval curves and curve superpositions
   (`MeasureTheory.clampUnitCurve`, `MeasureTheory.IsSimpleOrConstLipCurve`,
   `MeasureTheory.IsCurveSuperposition`)**:
   establishes the exact total variation identity $|F_{\widetilde{\gamma}}| = \mathcal{H}^1
   \llcorner \mathrm{range}(\gamma)$, distributional divergence, closed-support containment, and
   the zero-cancellation curve superposition predicate.
2. **Curve multiplicity and Tonelli rectifiability (`MeasureTheory.curveMultiplicity`)**:
   proves closedness of the curve incidence relation, upper semicontinuity and Borel measurability
   of the curve multiplicity $\theta_\eta(x) = \eta\{\gamma \mid x \in \mathrm{range}(\gamma)\}$,
   the Tonelli multiplicity identity $\int_B \theta_\eta \, d\mathcal{H}^1 =
   \int |F_{\widetilde{\gamma}}|(B) \, d\eta(\gamma)$ on Borel sets of finite
   $\mathcal{H}^1$-measure, rectifiability of $\{\theta_\eta > 0\}$, density identification
   $\theta_\eta = \|\xi\|$ $\mathcal{H}^1$-a.e., and finite superlevel-set $\mathcal{H}^1$-measure
   via Frostman's lemma.
3. **Base cases and sharpness counterexamples under standard Lean axioms**:
   verifies the Smirnov decomposition unconditionally for the zero flux with overlapping marginals
   and for a single directed segment flux on $\mathbb{R}^2$, shows that dropping
   `IsDivMeasureField` breaks the Šilhavý decomposition (via a nonzero Dirac vector measure), and
   shows that a nonzero solenoidal circulation component $F_0 \neq 0$ is unavoidable in Smirnov's
   decomposition (via the triangular loop on $\mathbb{R}^2$).

## Main declarations

- `MeasureTheory.clampUnitCurve`, `MeasureTheory.IsSimpleOrConstLipCurve`,
  `MeasureTheory.IsSimpleOrConstLipCurve.variation_eq`,
  `MeasureTheory.IsSimpleOrConstLipCurve.hasDistDiv`,
  `MeasureTheory.IsSimpleOrConstLipCurve.range_subset_of_variation_compl_eq_zero`,
  `MeasureTheory.IsCurveSuperposition`, `MeasureTheory.isCurveSuperposition_def`
- `MeasureTheory.curveMultiplicity`, `MeasureTheory.isClosed_curveIncidence`,
  `MeasureTheory.upperSemicontinuous_curveMultiplicity`,
  `MeasureTheory.measurable_curveMultiplicity`,
  `MeasureTheory.isClosed_setOf_le_curveMultiplicity`,
  `MeasureTheory.curveMultiplicity_le_measure_univ`,
  `MeasureTheory.lintegral_curveMultiplicity_eq`,
  `MeasureTheory.hausdorffMeasure_curveMultiplicity_pos_diff_eq_zero`,
  `MeasureTheory.countablyRectifiable_curveMultiplicity_pos`,
  `MeasureTheory.ae_eq_curveMultiplicity_of_smirnov`,
  `MeasureTheory.hausdorffMeasure_setOf_le_curveMultiplicity_lt_top`
- `MeasureTheory.smirnov_zero_flux_overlapping`,
  `MeasureTheory.smirnov_and_silhavy_segment_fin2`,
  `MeasureTheory.exists_not_silhavy_decomposable_dirac_fin2`,
  `MeasureTheory.exists_nonzero_solenoidal_loop_smirnov_forced_fin2`
-/

public section

open Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace MeasureTheory
/-! ### Section 3: Unit-Interval Curves, Clamping, and Curve Multiplicity -/

section CurveMultiplicity

variable {n : ℕ}

/-- Clamps a continuous curve $\gamma \in C([0, 1], \mathbb{R}^n)$ to a globally defined curve
$\mathbb{R} \to \mathbb{R}^n$ constant on $(-\infty, 0]$ and $[1, \infty)$. -/
def clampUnitCurve (γ : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n))) :
    ℝ → EuclideanSpace ℝ (Fin n) :=
  fun t ↦ γ ⟨max 0 (min 1 t), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩

/-- Definitional evaluation formula for `clampUnitCurve`. -/
theorem clampUnitCurve_def (γ : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n))) (t : ℝ) :
    clampUnitCurve γ t =
      γ ⟨max 0 (min 1 t), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩ := by
  rfl

@[simp]
theorem clampUnitCurve_of_mem (γ : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    clampUnitCurve γ t = γ ⟨t, ht⟩ := by
  simp only [clampUnitCurve]
  congr 1
  exact Subtype.ext (by simp [min_eq_right ht.2, max_eq_right ht.1])

theorem clampUnitCurve_zero (γ : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n))) :
    clampUnitCurve γ 0 = γ ⟨0, left_mem_Icc.mpr zero_le_one⟩ :=
  clampUnitCurve_of_mem γ (left_mem_Icc.mpr zero_le_one)

theorem clampUnitCurve_one (γ : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n))) :
    clampUnitCurve γ 1 = γ ⟨1, right_mem_Icc.mpr zero_le_one⟩ :=
  clampUnitCurve_of_mem γ (right_mem_Icc.mpr zero_le_one)

@[simp]
theorem range_clampUnitCurve_Icc (γ : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n))) :
    clampUnitCurve γ '' Icc (0 : ℝ) 1 = range γ := by
  ext y
  simp only [mem_image, mem_range]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, (clampUnitCurve_of_mem γ ht).symm⟩
  · rintro ⟨⟨t, ht⟩, rfl⟩
    exact ⟨t, ht, clampUnitCurve_of_mem γ ht⟩

/-- Predicate asserting that $\gamma \in C([0, 1], \mathbb{R}^n)$ has constant speed on $[0, 1]$
and is either simple (injective) or constant. -/
def IsSimpleOrConstLipCurve (γ : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n))) : Prop :=
  (∃ K : ℝ≥0, HasConstantSpeedOnWith (clampUnitCurve γ) (Icc (0 : ℝ) 1) K) ∧
    (Function.Injective γ ∨ ∀ s t, γ s = γ t)

/-- Definitional expansion of `IsSimpleOrConstLipCurve`. -/
theorem isSimpleOrConstLipCurve_def (γ : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n))) :
    IsSimpleOrConstLipCurve γ ↔
      (∃ K : ℝ≥0, HasConstantSpeedOnWith (clampUnitCurve γ) (Icc (0 : ℝ) 1) K) ∧
        (Function.Injective γ ∨ ∀ s t, γ s = γ t) :=
  Iff.rfl

/-- Every simple or constant constant-speed curve is Lipschitz on $[0, 1]$. -/
theorem IsSimpleOrConstLipCurve.exists_lipschitzOnWith
    {γ : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n))} (hγ : IsSimpleOrConstLipCurve γ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (clampUnitCurve γ) (Icc (0 : ℝ) 1) := by
  obtain ⟨K, hK⟩ := hγ.1
  exact ⟨K, hK.lipschitzOnWith⟩

private lemma euclideanHausdorffMeasure_singleton_zero (x : EuclideanSpace ℝ (Fin n)) :
    μHE[1] ({x} : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
  rcases Measure.euclideanHausdorffMeasure_zero_or_top
    (X := EuclideanSpace ℝ (Fin n)) (d₁ := 0) (d₂ := 1) Nat.zero_lt_one {x} with h | h
  · exact h
  · exfalso
    simp at h

/-- For any simple or constant constant-speed curve $\gamma \in C([0, 1], \mathbb{R}^n)$,
$|F_{\widetilde{\gamma}}| = \mathcal{H}^1 \llcorner \mathrm{range}(\gamma)$. -/
theorem IsSimpleOrConstLipCurve.variation_eq
    {γ : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n))} (hγ : IsSimpleOrConstLipCurve γ) :
    (curveVectorMeasure (clampUnitCurve γ)).variation = μHE[1].restrict (range γ) := by
  obtain ⟨K, hK⟩ := hγ.exists_lipschitzOnWith
  rcases hγ.2 with hinj | hconst
  · have hinjOn : InjOn (clampUnitCurve γ) (Icc (0 : ℝ) 1) := fun s hs t ht hst ↦ by
      rw [clampUnitCurve_of_mem γ hs, clampUnitCurve_of_mem γ ht] at hst
      exact congrArg Subtype.val (hinj hst)
    rw [variation_curveVectorMeasure_of_injOn hK hinjOn, range_clampUnitCurve_Icc]
  · let c : EuclideanSpace ℝ (Fin n) := γ ⟨0, left_mem_Icc.mpr zero_le_one⟩
    have hclamp_const : clampUnitCurve γ = fun _ ↦ c := by
      funext t
      exact hconst _ _
    have hderiv0 : deriv (clampUnitCurve γ) = 0 := by rw [hclamp_const]; exact deriv_const' c
    have hcurv0 : curveVectorMeasure (clampUnitCurve γ) = 0 := by
      rw [curveVectorMeasure_def, hderiv0, withDensityᵥ_zero, VectorMeasure.map_zero]
    have hrange : range γ = {c} := by
      ext y; simp only [mem_range, mem_singleton_iff]
      exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ hconst t _, fun hy ↦ ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, hy.symm⟩⟩
    rw [hcurv0, VectorMeasure.variation_zero, hrange,
      Measure.restrict_eq_zero.mpr (euclideanHausdorffMeasure_singleton_zero c)]

/-- Every simple or constant constant-speed curve $\gamma$ satisfies
$\mathrm{div}(F_{\widetilde{\gamma}}) = \delta_{\gamma(0)} - \delta_{\gamma(1)}$. -/
theorem IsSimpleOrConstLipCurve.hasDistDiv
    {γ : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n))} (hγ : IsSimpleOrConstLipCurve γ) :
    HasDistDiv (curveVectorMeasure (clampUnitCurve γ))
      (Measure.dirac (γ ⟨0, left_mem_Icc.mpr zero_le_one⟩))
      (Measure.dirac (γ ⟨1, right_mem_Icc.mpr zero_le_one⟩)) := by
  obtain ⟨K, hK⟩ := hγ.exists_lipschitzOnWith
  simpa only [clampUnitCurve_zero, clampUnitCurve_one] using hasDistDiv_curveVectorMeasure hK

/-- If $\gamma$ is simple or constant with constant speed, $K \subseteq \mathbb{R}^n$ is closed,
$|F_{\widetilde{\gamma}}|(K^c) = 0$, and $\gamma(0) \in K$, then $\mathrm{range}(\gamma)
\subseteq K$. -/
theorem IsSimpleOrConstLipCurve.range_subset_of_variation_compl_eq_zero
    {γ : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n))} (hγ : IsSimpleOrConstLipCurve γ)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosed K)
    (hvar : (curveVectorMeasure (clampUnitCurve γ)).variation Kᶜ = 0)
    (h0 : γ ⟨0, left_mem_Icc.mpr zero_le_one⟩ ∈ K) :
    range γ ⊆ K := by
  rcases hγ.2 with hinj | hconst
  · rintro _ ⟨t, rfl⟩
    by_contra htK
    let U : Set (Icc (0 : ℝ) 1) := γ ⁻¹' Kᶜ
    have hU_open : IsOpen U := hK.isOpen_compl.preimage γ.continuous
    have htU : t ∈ U := htK
    have h0U : (⟨0, left_mem_Icc.mpr zero_le_one⟩ : Icc (0 : ℝ) 1) ∉ U := fun h ↦ h h0
    have ht_ne_zero : t ≠ ⟨0, left_mem_Icc.mpr zero_le_one⟩ := fun h ↦ h0U (h ▸ htU)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hU_open t htU
    have ht_pos : (0 : ℝ) < t.1 := lt_of_le_of_ne t.2.1 (fun h ↦ ht_ne_zero (Subtype.ext h.symm))
    let a : ℝ := max 0 (t.1 - δ / 2)
    have ha_lt_t : a < t.1 := max_lt ht_pos (by linarith)
    have ha_mem : a ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, ha_lt_t.le.trans t.2.2⟩
    let a' : Icc (0 : ℝ) 1 := ⟨a, ha_mem⟩
    have hIcc_sub : Icc a' t ⊆ U := by
      intro s hs
      refine hδ_sub ?_
      have hst : s.1 ≤ t.1 := hs.2
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst),
        neg_sub]
      have hsa : t.1 - δ / 2 ≤ s.1 := (le_max_right _ _).trans hs.1
      linarith
    have hsub_range : γ '' Icc a' t ⊆ Kᶜ ∩ range γ := by
      rintro y ⟨s, hs, rfl⟩
      exact ⟨hIcc_sub hs, mem_range_self s⟩
    have hne : γ a' ≠ γ t := fun h ↦ ha_lt_t.ne (congrArg Subtype.val (hinj h))
    have hconn : IsConnected (γ '' Icc a' t) :=
      (isConnected_Icc (show a' ≤ t from ha_lt_t.le)).image γ γ.continuous.continuousOn
    have hH1_pos : 0 < μHE[1] (γ '' Icc a' t) := by
      rw [Measure.euclideanHausdorffMeasure_one]
      let p : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ dist (γ a') x
      have hp_lip : LipschitzWith 1 p := LipschitzWith.dist_right (γ a')
      have hp_img : Icc (0 : ℝ) (dist (γ a') (γ t)) ⊆ p '' (γ '' Icc a' t) :=
        (hconn.image p hp_lip.continuous.continuousOn).isPreconnected.Icc_subset
          ⟨γ a', mem_image_of_mem γ (left_mem_Icc.mpr ha_lt_t.le), dist_self _⟩
          ⟨γ t, mem_image_of_mem γ (right_mem_Icc.mpr ha_lt_t.le), rfl⟩
      have hpos_vol : 0 < μH[1] (p '' (γ '' Icc a' t)) := by
        rw [hausdorffMeasure_real]
        exact (by rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_pos]; exact dist_pos.mpr hne :
          0 < volume (Icc (0 : ℝ) (dist (γ a') (γ t)))).trans_le (measure_mono hp_img)
      have hle := hp_lip.lipschitzOnWith.hausdorffMeasure_image_le (s := γ '' Icc a' t) zero_le_one
      simp only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] at hle
      exact hpos_vol.trans_le hle
    rw [hγ.variation_eq, Measure.restrict_apply hK.isOpen_compl.measurableSet] at hvar
    exact hH1_pos.ne' (measure_mono_null hsub_range hvar)
  · rintro _ ⟨t, rfl⟩
    rw [hconst t ⟨0, left_mem_Icc.mpr zero_le_one⟩]; exact h0

/-- A finite Borel measure $\eta$ on $C([0, 1], \mathbb{R}^n)$ is a *zero-cancellation curve
superposition* representing a vector measure $G$ from $\mu_+$ to $\mu_-$ if $\eta$-almost every
curve is a simple or constant constant-speed Lipschitz curve, its initial and terminal endpoint
marginals are $\mu_+$ and $\mu_-$, bounded Borel vector fields pair with $G$ by integrating curve
line integrals against $\eta$, and $|G|(B) = \int |F_{\widetilde{\gamma}}|(B)\,\mathrm{d}\eta$
for every Borel set $B$. -/
def IsCurveSuperposition
    (G : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (μp μm : Measure (EuclideanSpace ℝ (Fin n)))
    (η : Measure C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n))) : Prop :=
  IsFiniteMeasure η ∧
    (∀ᵐ γ ∂η, IsSimpleOrConstLipCurve γ) ∧
    Measure.map (fun γ ↦ γ ⟨0, left_mem_Icc.mpr zero_le_one⟩) η = μp ∧
    Measure.map (fun γ ↦ γ ⟨1, right_mem_Icc.mpr zero_le_one⟩) η = μm ∧
    (∀ φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      Measurable φ → (∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C) →
      ∫ᵛ x, φ x ∂[innerSL ℝ; G] =
        ∫ γ, (∫ t in Icc (0 : ℝ) 1,
          ⟪φ (clampUnitCurve γ t), deriv (clampUnitCurve γ) t⟫_ℝ) ∂η) ∧
    (∀ B : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet B →
      G.variation B = ∫⁻ γ, (curveVectorMeasure (clampUnitCurve γ)).variation B ∂η)

/-- Definitional expansion of `IsCurveSuperposition`. -/
theorem isCurveSuperposition_def
    (G : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (μp μm : Measure (EuclideanSpace ℝ (Fin n)))
    (η : Measure C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n))) :
    IsCurveSuperposition G μp μm η ↔
      IsFiniteMeasure η ∧
        (∀ᵐ γ ∂η, IsSimpleOrConstLipCurve γ) ∧
        Measure.map (fun γ ↦ γ ⟨0, left_mem_Icc.mpr zero_le_one⟩) η = μp ∧
        Measure.map (fun γ ↦ γ ⟨1, right_mem_Icc.mpr zero_le_one⟩) η = μm ∧
        (∀ φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          Measurable φ → (∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C) →
          ∫ᵛ x, φ x ∂[innerSL ℝ; G] =
            ∫ γ, (∫ t in Icc (0 : ℝ) 1,
              ⟪φ (clampUnitCurve γ t), deriv (clampUnitCurve γ) t⟫_ℝ) ∂η) ∧
        (∀ B : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet B →
          G.variation B = ∫⁻ γ, (curveVectorMeasure (clampUnitCurve γ)).variation B ∂η) :=
  Iff.rfl

/-- The curve multiplicity $\theta_\eta(x) = \eta(\{\gamma \in C([0, 1], \mathbb{R}^n) \mid
x \in \mathrm{range}(\gamma)\})$ induced by a Borel measure $\eta$ on $C([0, 1], \mathbb{R}^n)$. -/
noncomputable def curveMultiplicity
    (η : Measure C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  η {γ | x ∈ range γ}

/-- Definitional expansion of `curveMultiplicity`. -/
theorem curveMultiplicity_def (η : Measure C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    curveMultiplicity η x = η {γ | x ∈ range γ} := by
  rfl

/-- The curve incidence relation $\{(x, \gamma) \mid x \in \mathrm{range}(\gamma)\}$ is closed
in $\mathbb{R}^n \times C([0, 1], \mathbb{R}^n)$. -/
theorem isClosed_curveIncidence :
    IsClosed {p : EuclideanSpace ℝ (Fin n) × C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) |
      p.1 ∈ range p.2} := by
  let _ : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  rw [← isSeqClosed_iff_isClosed]
  intro u p hu hlim
  choose t ht using hu
  obtain ⟨t₀, -, φ, hφ, ht_lim⟩ :=
    isCompact_univ.isSeqCompact (fun k ↦ mem_univ (t k))
  have h1 : Tendsto (fun k ↦ (u (φ k)).1) atTop (𝓝 p.1) :=
    (continuous_fst.continuousAt.tendsto.comp hlim).comp hφ.tendsto_atTop
  have h2 : Tendsto (fun k ↦ (u (φ k)).2 (t (φ k))) atTop (𝓝 (p.2 t₀)) := by
    have hpair : Tendsto (fun k ↦ ((u (φ k)).2, t (φ k))) atTop (𝓝 (p.2, t₀)) :=
      ((continuous_snd.continuousAt.tendsto.comp hlim).comp hφ.tendsto_atTop).prodMk_nhds ht_lim
    exact (continuous_eval.continuousAt.tendsto.comp hpair)
  have heq : (fun k ↦ (u (φ k)).2 (t (φ k))) = fun k ↦ (u (φ k)).1 := funext fun k ↦ ht (φ k)
  rw [heq] at h2
  exact ⟨t₀, tendsto_nhds_unique h2 h1⟩

/-- The vertical section $\{\gamma \mid x \in \mathrm{range}(\gamma)\}$ is closed in
$C([0, 1], \mathbb{R}^n)$. -/
theorem isClosed_setOf_mem_range (x : EuclideanSpace ℝ (Fin n)) :
    IsClosed {γ : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) | x ∈ range γ} :=
  isClosed_curveIncidence.preimage (continuous_const.prodMk continuous_id)

/-- For any finite Borel measure $\eta$ on $C([0, 1], \mathbb{R}^n)$, the curve multiplicity
$x \mapsto \theta_\eta(x)$ is upper semicontinuous. -/
theorem upperSemicontinuous_curveMultiplicity
    (η : Measure C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure η] :
    UpperSemicontinuous (curveMultiplicity η) := by
  rw [upperSemicontinuous_iff_isClosed_preimage]
  intro c
  rw [← isSeqClosed_iff_isClosed]
  intro u x hu hlim
  simp only [mem_preimage, mem_Ici] at hu ⊢
  let S : ℕ → Set C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) := fun k ↦
    {γ | u k ∈ range γ}
  let T : ℕ → Set C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) := fun m ↦ ⋃ k ≥ m, S k
  have hT_meas : ∀ m, MeasurableSet (T m) := fun m ↦
    MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦
      (isClosed_setOf_mem_range (u k)).measurableSet
  have hT_anti : Antitone T := fun i j hij ↦
    iUnion₂_mono' fun k hk ↦ ⟨k, hij.trans hk, Subset.rfl⟩
  have hInter_sub : (⋂ m : ℕ, T m) ⊆ {γ | x ∈ range γ} := by
    intro γ hγ
    have hfreq : ∀ m : ℕ, ∃ k ≥ m, u k ∈ range γ := by
      intro m
      obtain ⟨k, hk, hmem⟩ := mem_iUnion₂.mp (mem_iInter.mp hγ m)
      exact ⟨k, hk, hmem⟩
    let φ : ℕ → ℕ := Nat.rec (Classical.choose (hfreq 0))
      (fun _ prev ↦ Classical.choose (hfreq (prev + 1)))
    have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_succ_le (Classical.choose_spec (hfreq (φ k + 1))).1
    have hφ_mem : ∀ k, u (φ k) ∈ range γ := by
      intro k
      cases k with
      | zero => exact (Classical.choose_spec (hfreq 0)).2
      | succ k => exact (Classical.choose_spec (hfreq (φ k + 1))).2
    have hrange_closed : IsClosed (range γ) := by
      let _ : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
      exact (isCompact_range γ.continuous).isClosed
    exact hrange_closed.mem_of_tendsto (hlim.comp hφ_strict.tendsto_atTop)
      (Eventually.of_forall hφ_mem)
  have hlim_T : Tendsto (fun m ↦ η (T m)) atTop (𝓝 (η (⋂ m : ℕ, T m))) :=
    tendsto_measure_iInter_atTop (fun m ↦ (hT_meas m).nullMeasurableSet) hT_anti
      ⟨0, measure_ne_top η _⟩
  have hc_le_T : ∀ m : ℕ, c ≤ η (T m) := fun m ↦
    (hu m).trans (measure_mono fun γ hγ ↦ mem_iUnion₂.mpr ⟨m, le_rfl, hγ⟩)
  have hc_le_inter : c ≤ η (⋂ m : ℕ, T m) :=
    ge_of_tendsto' hlim_T hc_le_T
  exact hc_le_inter.trans (measure_mono hInter_sub)

/-- For any finite Borel measure $\eta$ on $C([0, 1], \mathbb{R}^n)$, `curveMultiplicity η` is
Borel measurable. -/
@[fun_prop]
theorem measurable_curveMultiplicity
    (η : Measure C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure η] :
    Measurable (curveMultiplicity η) :=
  (upperSemicontinuous_curveMultiplicity η).measurable

/-- Every superlevel set $\{x \mid c \le \theta_\eta(x)\}$ of a finite curve measure $\eta$ is
closed. -/
theorem isClosed_setOf_le_curveMultiplicity
    (η : Measure C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure η] (c : ℝ≥0∞) :
    IsClosed {x | c ≤ curveMultiplicity η x} :=
  (upperSemicontinuous_curveMultiplicity η).isClosed_preimage c

/-- The curve multiplicity is uniformly bounded by the total mass $\eta(\mathrm{univ})$. -/
theorem curveMultiplicity_le_measure_univ
    (η : Measure C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    curveMultiplicity η x ≤ η univ :=
  measure_mono (subset_univ _)

/-- The set of constant curves in $C([0, 1], \mathbb{R}^n)$ is closed. -/
private lemma isClosed_constCurves :
    IsClosed {γ : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) | ∀ s t, γ s = γ t} := by
  have heq : {γ : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) | ∀ s t, γ s = γ t} =
      ⋂ s : Icc (0 : ℝ) 1, ⋂ t : Icc (0 : ℝ) 1, {γ | γ s = γ t} := by
    ext γ
    simp only [mem_ofPred_eq, mem_iInter]
  rw [heq]
  exact isClosed_iInter fun s ↦ isClosed_iInter fun t ↦
    isClosed_eq (continuous_eval_const s) (continuous_eval_const t)

/-- **Tonelli multiplicity identity.** If $\eta$ is a finite Borel measure on
$C([0, 1], \mathbb{R}^n)$ concentrated on simple or constant constant-speed curves and
$B \subseteq \mathbb{R}^n$ is a Borel set with $\mathcal{H}^1(B) < \infty$, then
$\int_B \theta_\eta \, d\mathcal{H}^1 = \int |F_{\widetilde{\gamma}}|(B) \, d\eta(\gamma)$. -/
theorem lintegral_curveMultiplicity_eq
    (η : Measure C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure η]
    (hη : ∀ᵐ γ ∂η, IsSimpleOrConstLipCurve γ)
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB : MeasurableSet B) (hBfin : μHE[1] B < ⊤) :
    ∫⁻ x in B, curveMultiplicity η x ∂μHE[1] =
      ∫⁻ γ, (curveVectorMeasure (clampUnitCurve γ)).variation B ∂η := by
  let _ : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  let _ : SecondCountableTopology C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) := inferInstance
  let Const : Set C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) := {γ | ∀ s t, γ s = γ t}
  let Inc : Set (EuclideanSpace ℝ (Fin n) × C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n))) :=
    {p | p.1 ∈ range p.2} \ (univ ×ˢ Const)
  have hInc_meas : MeasurableSet Inc :=
    isClosed_curveIncidence.measurableSet.diff
      (MeasurableSet.univ.prod isClosed_constCurves.measurableSet)
  let μB : Measure (EuclideanSpace ℝ (Fin n)) := μHE[1].restrict B
  have hμB_fin : IsFiniteMeasure μB := ⟨by rw [Measure.restrict_apply_univ]; exact hBfin⟩
  let ev0 : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) :=
    fun γ ↦ γ ⟨0, left_mem_Icc.mpr zero_le_one⟩
  have hev0_meas : Measurable ev0 := ContinuousMap.measurable_eval _
  have hν_fin : IsFiniteMeasure (Measure.map ev0 η) := Measure.isFiniteMeasure_map η ev0
  have hatoms_cnt : ({x : EuclideanSpace ℝ (Fin n) | 0 < Measure.map ev0 η {x}}).Countable := by
    refine Measure.countable_meas_pos_of_disjoint_of_meas_iUnion_ne_top (Measure.map ev0 η)
      (As := fun x : EuclideanSpace ℝ (Fin n) ↦ ({x} : Set (EuclideanSpace ℝ (Fin n))))
      (fun _ ↦ measurableSet_singleton _) (fun x y hxy ↦ disjoint_singleton.mpr hxy)
      (measure_ne_top _ _)
  have hatoms_H1 : μHE[1] {x : EuclideanSpace ℝ (Fin n) | 0 < Measure.map ev0 η {x}} = 0 := by
    rw [← biUnion_of_singleton {x : EuclideanSpace ℝ (Fin n) | 0 < Measure.map ev0 η {x}},
      measure_biUnion_null_iff hatoms_cnt]
    exact fun x _ ↦ euclideanHausdorffMeasure_singleton_zero x
  have hae_const : ∀ᵐ x ∂μB,
      η ({γ : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) | x ∈ range γ} ∩ Const) = 0 := by
    have hae0 : ∀ᵐ x ∂μHE[1], Measure.map ev0 η {x} = 0 := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hatoms_H1] with x hx
      exact nonpos_iff_eq_zero.mp (not_lt.mp hx)
    filter_upwards [ae_restrict_of_ae hae0] with x hx
    refine measure_mono_null (t := ev0 ⁻¹' {x}) ?_ ?_
    · intro γ ⟨⟨t, ht⟩, hconst⟩
      simp only [mem_preimage, mem_singleton_iff, ev0]
      rw [hconst _ t, ht]
    · rwa [← Measure.map_apply hev0_meas (measurableSet_singleton x)]
  let oneP : EuclideanSpace ℝ (Fin n) × C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) → ℝ≥0∞ := 1
  let oneC : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) → ℝ≥0∞ := 1
  let oneE : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := 1
  have hLHS : ∫⁻ x in B, curveMultiplicity η x ∂μHE[1] =
      ∫⁻ x, ∫⁻ γ, Inc.indicator oneP (x, γ) ∂η ∂μB := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae_const] with x hx
    have hsec_eq : {γ : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) | (x, γ) ∈ Inc} =
        {γ : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) | x ∈ range γ} \ Const := by
      ext γ; simp [Inc]
    have hsec_meas : MeasurableSet
        {γ : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) | (x, γ) ∈ Inc} := by
      rw [hsec_eq]
      exact (isClosed_setOf_mem_range x).measurableSet.diff isClosed_constCurves.measurableSet
    have hind : (fun γ ↦ Inc.indicator oneP (x, γ)) =
        ({γ | (x, γ) ∈ Inc}).indicator oneC := by
      funext γ; by_cases h : (x, γ) ∈ Inc
      · have h' : γ ∈ {γ | (x, γ) ∈ Inc} := h
        rw [indicator_of_mem h, indicator_of_mem h']; rfl
      · have h' : γ ∉ {γ | (x, γ) ∈ Inc} := h
        rw [indicator_of_notMem h, indicator_of_notMem h']
    rw [hind, show oneC = (1 : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) → ℝ≥0∞) from rfl,
      lintegral_indicator_one hsec_meas, hsec_eq, curveMultiplicity_def]
    have hsplit : {γ : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) | x ∈ range γ} =
        ({γ : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) | x ∈ range γ} \ Const) ∪
        ({γ : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) | x ∈ range γ} ∩ Const) :=
      (sdiff_union_inter _ _).symm
    have hdisj : Disjoint
        ({γ : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) | x ∈ range γ} \ Const)
        ({γ : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) | x ∈ range γ} ∩ Const) :=
      disjoint_sdiff_self_left.mono_right inter_subset_right
    conv_lhs => rw [hsplit]
    rw [measure_union hdisj
      ((isClosed_setOf_mem_range x).measurableSet.inter isClosed_constCurves.measurableSet),
      hx, add_zero]
  have hRHS : ∫⁻ γ, (curveVectorMeasure (clampUnitCurve γ)).variation B ∂η =
      ∫⁻ γ, ∫⁻ x, Inc.indicator oneP (x, γ) ∂μB ∂η := by
    refine lintegral_congr_ae ?_
    filter_upwards [hη] with γ hγ
    rw [hγ.variation_eq, Measure.restrict_apply hB]
    by_cases hconst : γ ∈ Const
    · have hind : (fun x ↦ Inc.indicator oneP (x, γ)) = fun _ ↦ 0 := funext fun x ↦
        indicator_of_notMem (show (x, γ) ∉ Inc from fun h ↦ h.2 ⟨trivial, hconst⟩) oneP
      rw [hind, lintegral_zero]
      have hrange : range γ = {ev0 γ} := by
        ext y; simp only [mem_range, mem_singleton_iff, ev0]
        exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ hconst t _, fun hy ↦ ⟨_, hy.symm⟩⟩
      rw [hrange]
      exact measure_mono_null inter_subset_right (euclideanHausdorffMeasure_singleton_zero (ev0 γ))
    · have hrange_meas : MeasurableSet (range γ) :=
        (isCompact_range γ.continuous).isClosed.measurableSet
      have hind : (fun x ↦ Inc.indicator oneP (x, γ)) = (range γ).indicator oneE := by
        funext x; by_cases hx : x ∈ range γ
        · have hmem : (x, γ) ∈ Inc := ⟨hx, fun h ↦ hconst h.2⟩
          rw [indicator_of_mem hmem, indicator_of_mem hx]; rfl
        · have hnot : (x, γ) ∉ Inc := fun h ↦ hx h.1
          rw [indicator_of_notMem hnot, indicator_of_notMem hx]
      rw [hind, show oneE = (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) from rfl,
        lintegral_indicator_one hrange_meas, Measure.restrict_apply hrange_meas, inter_comm]
  rw [hLHS, hRHS]
  have hf_meas : Measurable (Inc.indicator oneP) := measurable_const.indicator hInc_meas
  rw [← MeasureTheory.lintegral_prod _ hf_meas.aemeasurable,
    MeasureTheory.lintegral_prod_symm _ hf_meas.aemeasurable]

private lemma measurableSet_range_curve (γ : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n))) :
    MeasurableSet (range γ) := by
  let _ : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact (isCompact_range γ.continuous).isClosed.measurableSet

/-- **Null-set containment outside $S$ (`[BW, Prop. 4.2]` helper).** Under a Smirnov representation
for a field $G = (\mathcal{H}^1 \llcorner S) \cdot \xi + G^\perp$ with $G^\perp$
$\mathcal{H}^1$-diffuse, the positive-multiplicity set $\{\theta_\eta > 0\}$ is contained in $S$
up to an $\mathcal{H}^1$-null set. -/
theorem hausdorffMeasure_curveMultiplicity_pos_diff_eq_zero
    {G Gperp : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_meas : MeasurableSet S)
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hG_var : G.variation = (μHE[1].restrict S).withDensity (fun x ↦ ‖ξ x‖ₑ) + Gperp.variation)
    (hGperp_diff : IsH1Diffuse Gperp)
    {η : Measure C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure η]
    (hη : ∀ᵐ γ ∂η, IsSimpleOrConstLipCurve γ)
    (hvar_eq : ∀ B : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet B →
      G.variation B = ∫⁻ γ, (curveVectorMeasure (clampUnitCurve γ)).variation B ∂η) :
    μHE[1] ({x | 0 < curveMultiplicity η x} \ S) = 0 := by
  by_contra hne
  have hpos : 0 < μH[1] ({x | 0 < curveMultiplicity η x} \ S) := by
    rw [← Measure.euclideanHausdorffMeasure_one]; exact pos_iff_ne_zero.mpr hne
  have hE_meas : MeasurableSet ({x | 0 < curveMultiplicity η x} \ S) :=
    (measurableSet_lt measurable_const (measurable_curveMultiplicity η)).diff hS_meas
  obtain ⟨μF, C, hμF_fin, _, hμF_pos, hFrost⟩ :=
    exists_frostmanMeasure_of_measurableSet zero_le_one hE_meas hpos
  have hE_cov : {x | 0 < curveMultiplicity η x} \ S ⊆
      ⋃ k : ℕ, ({x | 0 < curveMultiplicity η x} \ S) ∩
        {x | (1 / (k + 1 : ℝ≥0∞)) ≤ curveMultiplicity η x} := fun x hx ↦ by
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hx.1.ne'
    refine mem_iUnion.mpr ⟨k, hx, ?_⟩
    exact (by rw [one_div]; exact ENNReal.inv_le_inv.mpr (by norm_cast; omega) :
      (1 : ℝ≥0∞) / (k + 1 : ℝ≥0∞) ≤ (k : ℝ≥0∞)⁻¹).trans hk.le
  have hex_k : ∃ k : ℕ, 0 < μF (({x | 0 < curveMultiplicity η x} \ S) ∩
      {x | (1 / (k + 1 : ℝ≥0∞)) ≤ curveMultiplicity η x}) := by
    by_contra hall; push Not at hall
    exact hμF_pos.ne'
      (measure_mono_null hE_cov (measure_iUnion_null fun k ↦ le_bot_iff.mp (hall k)))
  obtain ⟨k, hk_pos⟩ := hex_k
  let δ : ℝ≥0∞ := 1 / (k + 1 : ℝ≥0∞)
  have hδ_pos : 0 < δ := ENNReal.div_pos one_ne_zero (by finiteness)
  let B : Set (EuclideanSpace ℝ (Fin n)) :=
    ({x | 0 < curveMultiplicity η x} \ S) ∩ {x | δ ≤ curveMultiplicity η x}
  have hB_meas : MeasurableSet B :=
    hE_meas.inter (isClosed_setOf_le_curveMultiplicity η δ).measurableSet
  let μFB : Measure (EuclideanSpace ℝ (Fin n)) := μF.restrict B
  have hμFB_fin : IsFiniteMeasure μFB := inferInstance
  let oneP : EuclideanSpace ℝ (Fin n) × C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) → ℝ≥0∞ := 1
  let f : EuclideanSpace ℝ (Fin n) × C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) → ℝ≥0∞ :=
    {p | p.1 ∈ range p.2}.indicator oneP
  have hf_meas : Measurable f := measurable_const.indicator isClosed_curveIncidence.measurableSet
  have hsec_x : ∀ x, ∫⁻ γ, f (x, γ) ∂η = curveMultiplicity η x := fun x ↦ by
    have hind : (fun γ : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) ↦ f (x, γ)) =
        ({γ : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) | x ∈ range γ}).indicator
          (1 : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) → ℝ≥0∞) := by
      funext γ; dsimp only [f]; by_cases h : x ∈ range γ
      · have h₁ : (x, γ) ∈ {p : EuclideanSpace ℝ (Fin n) ×
            C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) | p.1 ∈ range p.2} := h
        have h₂ : γ ∈ {γ : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) | x ∈ range γ} := h
        rw [indicator_of_mem h₁, indicator_of_mem h₂]; rfl
      · have h₁ : (x, γ) ∉ {p : EuclideanSpace ℝ (Fin n) ×
            C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) | p.1 ∈ range p.2} := h
        have h₂ : γ ∉ {γ : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) | x ∈ range γ} := h
        rw [indicator_of_notMem h₁, indicator_of_notMem h₂]
    rw [hind, lintegral_indicator_one (isClosed_setOf_mem_range x).measurableSet,
      curveMultiplicity_def]
  have hsec_γ : ∀ γ, ∫⁻ x, f (x, γ) ∂μFB = μFB (range γ) := fun γ ↦ by
    have hind : (fun x ↦ f (x, γ)) =
        (range γ).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) := by
      funext x; dsimp only [f]; by_cases h : x ∈ range γ
      · have h₁ : (x, γ) ∈ {p : EuclideanSpace ℝ (Fin n) ×
            C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) | p.1 ∈ range p.2} := h
        rw [indicator_of_mem h₁, indicator_of_mem h]; rfl
      · have h₁ : (x, γ) ∉ {p : EuclideanSpace ℝ (Fin n) ×
            C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) | p.1 ∈ range p.2} := h
        rw [indicator_of_notMem h₁, indicator_of_notMem h]
    rw [hind, lintegral_indicator_one (measurableSet_range_curve γ)]
  have htonelli : ∫⁻ x, curveMultiplicity η x ∂μFB = ∫⁻ γ, μFB (range γ) ∂η := by
    simp_rw [← hsec_x, ← hsec_γ]
    rw [← MeasureTheory.lintegral_prod _ hf_meas.aemeasurable,
      MeasureTheory.lintegral_prod_symm _ hf_meas.aemeasurable]
  have hpos_int : 0 < ∫⁻ γ, μFB (range γ) ∂η := by
    rw [← htonelli]
    calc (0 : ℝ≥0∞) < δ * μF B := ENNReal.mul_pos hδ_pos.ne' hk_pos.ne'
      _ = ∫⁻ _ in B, δ ∂μF := by rw [setLIntegral_const]
      _ ≤ ∫⁻ x in B, curveMultiplicity η x ∂μF :=
          setLIntegral_mono_ae (measurable_curveMultiplicity η).aemeasurable
            (ae_of_all _ fun x hx ↦ hx.2)
  have hex_γ : ∃ γ₀, IsSimpleOrConstLipCurve γ₀ ∧ 0 < μFB (range γ₀) := by
    by_contra hno; push Not at hno
    have hzero : ∫⁻ γ, μFB (range γ) ∂η = 0 := by
      simp_rw [← hsec_γ]
      refine (lintegral_eq_zero_iff' hf_meas.lintegral_prod_left'.aemeasurable).mpr ?_
      filter_upwards [hη] with γ hγ
      rw [hsec_γ γ]; exact le_bot_iff.mp (hno γ hγ)
    exact hpos_int.ne' hzero
  obtain ⟨γ₀, hγ₀, hγ₀_pos⟩ := hex_γ
  have hrc₀ : MeasurableSet (range γ₀) := measurableSet_range_curve γ₀
  rw [Measure.restrict_apply hrc₀, inter_comm] at hγ₀_pos
  let A₀ : Set (EuclideanSpace ℝ (Fin n)) := B ∩ range γ₀
  have hA₀_meas : MeasurableSet A₀ := hB_meas.inter hrc₀
  have hA₀_H1_pos : 0 < μHE[1] A₀ := by
    rw [Measure.euclideanHausdorffMeasure_one]
    exact pos_iff_ne_zero.mpr (hFrost.hausdorffMeasure_ne_zero hγ₀_pos.ne')
  have hA₀_H1_lt : μHE[1] A₀ < ⊤ := by
    have hrg_lt : μHE[1] (range γ₀) < ⊤ := by
      have hvar_univ : (curveVectorMeasure (clampUnitCurve γ₀)).variation univ < ⊤ :=
        measure_lt_top _ _
      rwa [hγ₀.variation_eq, Measure.restrict_apply_univ] at hvar_univ
    exact (measure_mono inter_subset_right).trans_lt hrg_lt
  have hG_A₀ : G.variation A₀ = 0 := by
    rw [hG_var, add_apply, (isH1Diffuse_def Gperp).mp hGperp_diff A₀ hA₀_meas hA₀_H1_lt, add_zero,
      withDensity_apply _ hA₀_meas]
    have hdisj : A₀ ∩ S = ∅ := by
      ext x
      simp only [A₀, B, mem_inter_iff, Set.mem_sdiff, mem_empty_iff_false, iff_false, not_and]
      intro hx hxS; exact hx.1.1.2 hxS
    rw [Measure.restrict_restrict hA₀_meas, hdisj, Measure.restrict_empty, lintegral_zero_measure]
  have hcontra : 0 < G.variation A₀ := by
    rw [hvar_eq A₀ hA₀_meas, ← lintegral_curveMultiplicity_eq η hη hA₀_meas hA₀_H1_lt]
    calc (0 : ℝ≥0∞) < δ * μHE[1] A₀ := ENNReal.mul_pos hδ_pos.ne' hA₀_H1_pos.ne'
      _ = ∫⁻ _ in A₀, δ ∂μHE[1] := by rw [setLIntegral_const]
      _ ≤ ∫⁻ x in A₀, curveMultiplicity η x ∂μHE[1] :=
          setLIntegral_mono_ae (measurable_curveMultiplicity η).aemeasurable
            (ae_of_all _ fun x hx ↦ hx.1.2)
  exact hcontra.ne' hG_A₀

/-- **Countable $1$-rectifiability of positive multiplicity (`[BW, Prop. 4.2]`).** Under the
hypotheses of `hausdorffMeasure_curveMultiplicity_pos_diff_eq_zero`, if $S$ is countably
$1$-rectifiable then $\{x \mid \theta_\eta(x) > 0\}$ is countably $1$-rectifiable. -/
theorem countablyRectifiable_curveMultiplicity_pos
    {G Gperp : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_meas : MeasurableSet S)
    (hS_rect : TauCeti.CountablyRectifiable 1 S)
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hG_var : G.variation = (μHE[1].restrict S).withDensity (fun x ↦ ‖ξ x‖ₑ) + Gperp.variation)
    (hGperp_diff : IsH1Diffuse Gperp)
    {η : Measure C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure η]
    (hη : ∀ᵐ γ ∂η, IsSimpleOrConstLipCurve γ)
    (hvar_eq : ∀ B : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet B →
      G.variation B = ∫⁻ γ, (curveVectorMeasure (clampUnitCurve γ)).variation B ∂η) :
    TauCeti.CountablyRectifiable 1 {x | 0 < curveMultiplicity η x} :=
  hS_rect.mono_ae (ae_subset.mpr
    (hausdorffMeasure_curveMultiplicity_pos_diff_eq_zero hS_meas hG_var hGperp_diff hη hvar_eq))

/-- Every Borel countably $1$-rectifiable set is a countable union of Borel subsets of finite
$\mathcal{H}^1$-measure (hence $\mu\mathcal{H}^1 \llcorner S$ is $\sigma$-finite). -/
theorem sigmaFinite_euclideanHausdorffMeasure_restrict_of_countablyRectifiable
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_meas : MeasurableSet S)
    (hS_rect : TauCeti.CountablyRectifiable 1 S) :
    SigmaFinite (μHE[1].restrict S) := by
  obtain ⟨G, hG_lip, hnull⟩ := hS_rect.exists_lipschitzWith_cover
  choose K hK using hG_lip
  let P : ℕ × ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun p ↦
    G p.1 '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (p.2 : ℝ)
  have hP_H1 : ∀ p : ℕ × ℕ, μHE[1] (P p) < ⊤ := fun p ↦ by
    have hle := (hK p.1).lipschitzOnWith.euclideanHausdorffMeasure_image_le
      (s := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (p.2 : ℝ)) 1
    have hcb : μHE[1] (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (p.2 : ℝ)) < ⊤ := by
      rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume 1]
      exact measure_closedBall_lt_top
    exact hle.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hcb)
  let R₀ : Set (EuclideanSpace ℝ (Fin n)) := S \ ⋃ i : ℕ, range (G i)
  let fam : Set (Set (EuclideanSpace ℝ (Fin n))) := {Sᶜ, R₀} ∪ range P
  refine Measure.sigmaFinite_of_countable (S := fam) ?_ ?_ ?_
  · exact ((to_countable {Sᶜ, R₀}).union (countable_range P))
  · rintro A ((rfl | rfl) | ⟨p, rfl⟩)
    · rw [Measure.restrict_apply hS_meas.compl, compl_inter_self, measure_empty]
      exact ENNReal.zero_lt_top
    · exact (Measure.restrict_le_self _).trans_lt (hnull.symm ▸ ENNReal.zero_lt_top)
    · exact (Measure.restrict_le_self _).trans_lt (hP_H1 p)
  · ext x
    simp only [mem_sUnion, mem_univ, iff_true]
    by_cases hxS : x ∈ S
    · by_cases hxc : x ∈ ⋃ i : ℕ, range (G i)
      · obtain ⟨i, y, rfl⟩ := mem_iUnion.mp hxc
        obtain ⟨m, hm⟩ := exists_nat_ge ‖y‖
        refine ⟨P (i, m), Or.inr ⟨(i, m), rfl⟩, y, ?_, rfl⟩
        simpa [Metric.mem_closedBall, dist_zero_right] using hm
      · exact ⟨R₀, Or.inl (Or.inr rfl), hxS, hxc⟩
    · exact ⟨Sᶜ, Or.inl (Or.inl rfl), hxS⟩

/-- **Density identification (`[BW, Prop. 4.1]`).** Under the Smirnov and Šilhavý representations
of $G$, $\theta_\eta(x) = \|\xi(x)\|$ for $\mathcal{H}^1$-almost every $x \in S$. -/
theorem ae_eq_curveMultiplicity_of_smirnov
    {G Gperp : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_meas : MeasurableSet S)
    (hS_rect : TauCeti.CountablyRectifiable 1 S)
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hξ_meas : AEMeasurable (fun x ↦ ‖ξ x‖ₑ) (μHE[1].restrict S))
    (hG_var : G.variation = (μHE[1].restrict S).withDensity (fun x ↦ ‖ξ x‖ₑ) + Gperp.variation)
    (hGperp_diff : IsH1Diffuse Gperp)
    {η : Measure C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure η]
    (hη : ∀ᵐ γ ∂η, IsSimpleOrConstLipCurve γ)
    (hvar_eq : ∀ B : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet B →
      G.variation B = ∫⁻ γ, (curveVectorMeasure (clampUnitCurve γ)).variation B ∂η) :
    ∀ᵐ x ∂μHE[1].restrict S, curveMultiplicity η x = ‖ξ x‖ₑ := by
  have hsf : SigmaFinite (μHE[1].restrict S) :=
    sigmaFinite_euclideanHausdorffMeasure_restrict_of_countablyRectifiable hS_meas hS_rect
  change curveMultiplicity η =ᵐ[μHE[1].restrict S] fun x ↦ ‖ξ x‖ₑ
  rw [← withDensity_eq_iff_of_sigmaFinite (measurable_curveMultiplicity η).aemeasurable hξ_meas]
  ext B hB
  rw [withDensity_apply _ hB, withDensity_apply _ hB]
  let U : ℕ → Set (EuclideanSpace ℝ (Fin n)) := spanningSets (μHE[1].restrict S)
  have hU_meas : ∀ k, MeasurableSet (U k) := measurableSet_spanningSets (μHE[1].restrict S)
  let D : ℕ → Set (EuclideanSpace ℝ (Fin n)) := disjointed U
  have hB_eq : B = ⋃ k, B ∩ D k := by
    rw [← inter_iUnion, iUnion_disjointed, iUnion_spanningSets, inter_univ]
  have hpart_disj : Pairwise (Function.onFun Disjoint fun k ↦ B ∩ D k) := fun _ _ hij ↦
    (disjoint_disjointed U hij).mono inter_subset_right inter_subset_right
  have hpart_meas : ∀ k, MeasurableSet (B ∩ D k) :=
    fun k ↦ hB.inter (MeasurableSet.disjointed hU_meas k)
  rw [hB_eq, lintegral_iUnion hpart_meas hpart_disj, lintegral_iUnion hpart_meas hpart_disj]
  refine tsum_congr fun k ↦ ?_
  let A := B ∩ D k ∩ S
  have hA_meas : MeasurableSet A := (hpart_meas k).inter hS_meas
  have hA_fin : μHE[1] A < ⊤ := by
    have hle : μHE[1] A ≤ (μHE[1].restrict S) (U k) := by
      rw [Measure.restrict_apply (hU_meas k)]
      exact measure_mono
        (inter_subset_inter_left S (inter_subset_right.trans (disjointed_subset U k)))
    exact hle.trans_lt (measure_spanningSets_lt_top (μHE[1].restrict S) k)
  have hL : ∫⁻ x in B ∩ D k, curveMultiplicity η x ∂μHE[1].restrict S =
      ∫⁻ x in A, curveMultiplicity η x ∂μHE[1] := by rw [Measure.restrict_restrict (hpart_meas k)]
  have hR : ∫⁻ x in B ∩ D k, ‖ξ x‖ₑ ∂μHE[1].restrict S =
      (μHE[1].restrict S).withDensity (fun x ↦ ‖ξ x‖ₑ) A := by
    rw [withDensity_apply _ hA_meas, Measure.restrict_restrict hA_meas,
      Measure.restrict_restrict (hpart_meas k),
      show A ∩ S = B ∩ D k ∩ S by simp [A, inter_assoc]]
  rw [hL, hR, lintegral_curveMultiplicity_eq η hη hA_meas hA_fin, ← hvar_eq A hA_meas,
    hG_var, add_apply, (isH1Diffuse_def Gperp).mp hGperp_diff A hA_meas hA_fin, add_zero]

/-- **Finite $\mathcal{H}^1$-measure of positive multiplicity superlevel sets.** Under the
hypotheses of `ae_eq_curveMultiplicity_of_smirnov` with $\int_S \|\xi\| \, d\mathcal{H}^1 <
\infty$, every superlevel set $\{x \mid m \le \theta_\eta(x)\}$ ($m > 0$) has finite
$\mathcal{H}^1$-measure. -/
theorem hausdorffMeasure_setOf_le_curveMultiplicity_lt_top
    {G Gperp : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_meas : MeasurableSet S)
    (hS_rect : TauCeti.CountablyRectifiable 1 S)
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hξ_int : Integrable ξ (μHE[1].restrict S))
    (hG_var : G.variation = (μHE[1].restrict S).withDensity (fun x ↦ ‖ξ x‖ₑ) + Gperp.variation)
    (hGperp_diff : IsH1Diffuse Gperp)
    {η : Measure C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure η]
    (hη : ∀ᵐ γ ∂η, IsSimpleOrConstLipCurve γ)
    (hvar_eq : ∀ B : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet B →
      G.variation B = ∫⁻ γ, (curveVectorMeasure (clampUnitCurve γ)).variation B ∂η)
    {m : ℝ} (hm : 0 < m) :
    μHE[1] {x | ENNReal.ofReal m ≤ curveMultiplicity η x} < ⊤ := by
  have hm_pos : (0 : ℝ≥0∞) < ENNReal.ofReal m := ENNReal.ofReal_pos.mpr hm
  have hdiff0 : μHE[1] ({x | ENNReal.ofReal m ≤ curveMultiplicity η x} \ S) = 0 :=
    measure_mono_null (sdiff_subset_sdiff_left fun x hx ↦ hm_pos.trans_le hx)
      (hausdorffMeasure_curveMultiplicity_pos_diff_eq_zero hS_meas hG_var hGperp_diff hη hvar_eq)
  have hsub : {x | ENNReal.ofReal m ≤ curveMultiplicity η x} ⊆
      ({x | ENNReal.ofReal m ≤ curveMultiplicity η x} \ S) ∪
        ({x | ENNReal.ofReal m ≤ curveMultiplicity η x} ∩ S) := by
    intro x hx
    by_cases hxS : x ∈ S
    · exact Or.inr ⟨hx, hxS⟩
    · exact Or.inl ⟨hx, hxS⟩
  have hmarkov : ENNReal.ofReal m *
      (μHE[1].restrict S) {x | ENNReal.ofReal m ≤ curveMultiplicity η x} ≤
      ∫⁻ x, curveMultiplicity η x ∂μHE[1].restrict S :=
    mul_meas_ge_le_lintegral (measurable_curveMultiplicity η) (ENNReal.ofReal m)
  have hae := ae_eq_curveMultiplicity_of_smirnov hS_meas hS_rect
    hξ_int.aestronglyMeasurable.eNorm hG_var hGperp_diff hη hvar_eq
  rw [lintegral_congr_ae hae] at hmarkov
  have hint_lt : (∫⁻ x, ‖ξ x‖ₑ ∂μHE[1].restrict S) < ⊤ := hξ_int.hasFiniteIntegral
  have hfin_inter : (μHE[1].restrict S) {x | ENNReal.ofReal m ≤ curveMultiplicity η x} < ⊤ := by
    have hmul : ENNReal.ofReal m *
        (μHE[1].restrict S) {x | ENNReal.ofReal m ≤ curveMultiplicity η x} < ⊤ :=
      hmarkov.trans_lt hint_lt
    rcases eq_or_ne
        ((μHE[1].restrict S) {x | ENNReal.ofReal m ≤ curveMultiplicity η x}) 0 with h0 | hne
    · simp [h0]
    · exact ((ENNReal.mul_lt_top_iff.mp hmul).resolve_right (by simp [hne, hm])).2
  rw [Measure.restrict_apply (isClosed_setOf_le_curveMultiplicity η _).measurableSet] at hfin_inter
  calc μHE[1] {x | ENNReal.ofReal m ≤ curveMultiplicity η x}
      ≤ μHE[1] ({x | ENNReal.ofReal m ≤ curveMultiplicity η x} \ S) +
          μHE[1] ({x | ENNReal.ofReal m ≤ curveMultiplicity η x} ∩ S) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ = μHE[1] ({x | ENNReal.ofReal m ≤ curveMultiplicity η x} ∩ S) := by rw [hdiff0, zero_add]
    _ < ⊤ := hfin_inter

end CurveMultiplicity

/-! ### Section 4: Base Cases and Sharpness Counterexamples -/

section BaseCasesAndSharpness

variable {n : ℕ}

/-- **Base Case 1 (Zero flux with overlapping marginals).** For any finite Borel measure
$\mu$ on $\mathbb{R}^n$, the zero vector measure has $\mathrm{div}(0) = \mu - \mu$ and satisfies
the full Smirnov acyclic decomposition unconditionally with $F_0 = 0$, $G = 0$, and
$\eta = (\mathrm{const})_\# \mu$ supported on constant curves. -/
theorem smirnov_zero_flux_overlapping (μ : Measure (EuclideanSpace ℝ (Fin n)))
    [IsFiniteMeasure μ] :
    let F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) := 0
    let cMap : EuclideanSpace ℝ (Fin n) → C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) :=
      fun x ↦ ContinuousMap.const _ x
    let η : Measure C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) := Measure.map cMap μ
    HasDistDiv F μ μ ∧
      IsFiniteMeasure η ∧
      (∀ᵐ γ ∂η, IsSimpleOrConstLipCurve γ) ∧
      Measure.map (fun γ ↦ γ ⟨0, left_mem_Icc.mpr zero_le_one⟩) η = μ ∧
      Measure.map (fun γ ↦ γ ⟨1, right_mem_Icc.mpr zero_le_one⟩) η = μ ∧
      (∀ φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        Measurable φ → (∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C) →
        ∫ᵛ x, φ x ∂[innerSL ℝ; F] =
          ∫ γ, (∫ t in Icc (0 : ℝ) 1,
            ⟪φ (clampUnitCurve γ t), deriv (clampUnitCurve γ) t⟫_ℝ) ∂η) ∧
      (∀ B : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet B →
        F.variation B = ∫⁻ γ, (curveVectorMeasure (clampUnitCurve γ)).variation B ∂η) := by
  intro F cMap η
  let _ : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hcMap_cont : Continuous cMap := Metric.continuous_iff.mpr fun x ε hε ↦
    ⟨ε, hε, fun _ hy ↦ (ContinuousMap.dist_lt_iff hε).mpr fun _ ↦ hy⟩
  have hcMap_meas : Measurable cMap := hcMap_cont.measurable
  have hη_fin : IsFiniteMeasure η := Measure.isFiniteMeasure_map μ cMap
  have hdiv : HasDistDiv F μ μ := (hasDistDiv_def F μ μ).mpr
    ⟨inferInstance, inferInstance, inferInstance, fun _ _ _ ↦ by simp [F]⟩
  have hsimple : ∀ x : EuclideanSpace ℝ (Fin n), IsSimpleOrConstLipCurve (cMap x) := fun x ↦
    ⟨⟨0, fun a _ b _ ↦ by
      have h0 : eVariationOn (fun _ : ℝ ↦ x) (Icc (0 : ℝ) 1 ∩ Icc a b) = 0 :=
        le_antisymm (iSup_le fun ⟨_, _, _, _⟩ ↦ by simp) bot_le
      change eVariationOn (fun _ : ℝ ↦ x) _ = _; simp [h0]⟩, Or.inr fun _ _ ↦ rfl⟩
  have hae_const : ∀ᵐ γ ∂η, ∀ s t, γ s = γ t := by
    rw [ae_iff]
    change (Measure.map cMap μ) {γ : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) |
      ∀ s t, γ s = γ t}ᶜ = 0
    rw [Measure.map_apply hcMap_meas isClosed_constCurves.measurableSet.compl,
      show cMap ⁻¹' {γ | ∀ s t, γ s = γ t}ᶜ = ∅ by ext x; simp [cMap], measure_empty]
  have hae_simple : ∀ᵐ γ ∂η, IsSimpleOrConstLipCurve γ := by
    filter_upwards [hae_const] with γ hγ
    have hEq : γ = cMap (γ ⟨0, left_mem_Icc.mpr zero_le_one⟩) := by
      ext t i; exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) (hγ t _)
    exact hEq ▸ hsimple _
  have hmap0 : Measure.map (fun γ ↦ γ ⟨0, left_mem_Icc.mpr zero_le_one⟩) η = μ := by
    rw [Measure.map_map (ContinuousMap.measurable_eval _) hcMap_meas]; exact Measure.map_id
  have hmap1 : Measure.map (fun γ ↦ γ ⟨1, right_mem_Icc.mpr zero_le_one⟩) η = μ := by
    rw [Measure.map_map (ContinuousMap.measurable_eval _) hcMap_meas]; exact Measure.map_id
  refine ⟨hdiv, hη_fin, hae_simple, hmap0, hmap1, ?_, ?_⟩
  · intro φ _ _
    rw [VectorMeasure.integral_zero_vectorMeasure]
    refine (integral_eq_zero_of_ae ?_).symm
    filter_upwards [hae_const] with γ hγ
    have hconst : clampUnitCurve γ = fun _ ↦ γ ⟨0, left_mem_Icc.mpr zero_le_one⟩ :=
      funext fun _ ↦ hγ _ _
    rw [hconst, deriv_const']; simp
  · intro B _
    have hae_zero : ∀ᵐ γ ∂η, (curveVectorMeasure (clampUnitCurve γ)).variation B = 0 := by
      filter_upwards [hae_const] with γ hγ
      have hconst : clampUnitCurve γ = fun _ ↦ γ ⟨0, left_mem_Icc.mpr zero_le_one⟩ :=
        funext fun _ ↦ hγ _ _
      have hderiv0 : deriv (clampUnitCurve γ) = 0 := by rw [hconst]; exact deriv_const' _
      rw [curveVectorMeasure_def, hderiv0, withDensityᵥ_zero,
        VectorMeasure.map_zero, VectorMeasure.variation_zero]
      rfl
    rw [lintegral_congr_ae hae_zero, lintegral_zero]
    simp [F]

/-- **Base Case 2 (Single segment flux on $\mathbb{R}^2$).** For distinct points
$x \neq y$ in $\mathbb{R}^2$, the segment vector measure $F = F_{[x, y]}$ unconditionally
satisfies both the Smirnov decomposition (with $F_0 = 0$, $G = F$, and $\eta =
\delta_{\gamma_{x, y}}$) and the Šilhavý decomposition (with $S = [x, y]$, constant unit
direction $\xi = (y - x) / \|y - x\|$, $F^\perp = 0$, and $S_{|F|} = [x, y]$ up to an
$\mathcal{H}^1$-null set). -/
theorem smirnov_and_silhavy_segment_fin2 {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    let F := segmentVectorMeasure x y
    let γ₀ : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2)) :=
      ⟨fun t ↦ AffineMap.lineMap x y t.1,
        (lipschitzWith_lineMap x y).continuous.comp continuous_subtype_val⟩
    let η : Measure C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2)) := Measure.dirac γ₀
    let ξ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ (‖y - x‖⁻¹) • (y - x)
    HasDistDiv F (Measure.dirac x) (Measure.dirac y) ∧
      IsSimpleOrConstLipCurve γ₀ ∧
      (∀ᵐ γ ∂η, IsSimpleOrConstLipCurve γ) ∧
      Measure.map (fun γ ↦ γ ⟨0, left_mem_Icc.mpr zero_le_one⟩) η = Measure.dirac x ∧
      Measure.map (fun γ ↦ γ ⟨1, right_mem_Icc.mpr zero_le_one⟩) η = Measure.dirac y ∧
      (∀ φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
        Measurable φ → (∃ C : ℝ, ∀ z, ‖φ z‖ ≤ C) →
        ∫ᵛ z, φ z ∂[innerSL ℝ; F] =
          ∫ γ, (∫ t in Icc (0 : ℝ) 1,
            ⟪φ (clampUnitCurve γ t), deriv (clampUnitCurve γ) t⟫_ℝ) ∂η) ∧
      (∀ B : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet B →
        F.variation B = ∫⁻ γ, (curveVectorMeasure (clampUnitCurve γ)).variation B ∂η) ∧
      TauCeti.CountablyRectifiable 1 (segment ℝ x y) ∧
      Integrable ξ (μHE[1].restrict (segment ℝ x y)) ∧
      F = (μHE[1].restrict (segment ℝ x y)).withDensityᵥ ξ ∧
      densitySupport1 F.variation =ᵐ[μHE[1]] segment ℝ x y := by
  intro F γ₀ η ξ
  have hnorm_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)
  have hclamp_eq : EqOn (clampUnitCurve γ₀) (AffineMap.lineMap x y) (Icc (0 : ℝ) 1) :=
    fun t ht ↦ by rw [clampUnitCurve_of_mem γ₀ ht]; rfl
  have hF_eq : curveVectorMeasure (clampUnitCurve γ₀) = F := by
    change curveVectorMeasure (clampUnitCurve γ₀) = segmentVectorMeasure x y
    rw [segmentVectorMeasure_def]; exact curveVectorMeasure_congr hclamp_eq
  have hderiv_lm : ∀ t : ℝ,
      deriv (AffineMap.lineMap x y : ℝ → EuclideanSpace ℝ (Fin 2)) t = y - x :=
    fun t ↦ (AffineMap.hasDerivAt_lineMap (a := x) (b := y) (x := t)).deriv
  have hspeed : HasConstantSpeedOnWith (clampUnitCurve γ₀) (Icc (0 : ℝ) 1) (nndist x y) := by
    rw [hasConstantSpeedOnWith_iff_ordered]
    intro a ha b hb hab
    rw [inter_eq_right.mpr (Icc_subset_Icc ha.1 hb.2),
      eVariationOn.congr (hclamp_eq.mono (Icc_subset_Icc ha.1 hb.2))]
    have hvar_eq := ((lipschitzWith_lineMap x y).lipschitzOnWith.absolutelyContinuousOnInterval
      (a := a) (b := b)).eVariationOn_eq_lintegral_enorm_deriv
    rw [uIcc_of_le hab, uIoc_of_le hab] at hvar_eq
    rw [hvar_eq]; simp_rw [hderiv_lm]
    rw [setLIntegral_const, Real.volume_Ioc, ENNReal.ofReal_mul (NNReal.coe_nonneg _),
      ENNReal.ofReal_coe_nnreal, ← edist_nndist, edist_comm, eDist_eq_eNorm_sub]
  have hsimple : IsSimpleOrConstLipCurve γ₀ :=
    ⟨⟨nndist x y, hspeed⟩, Or.inl fun s t hst ↦ Subtype.ext (AffineMap.lineMap_injective ℝ hxy hst)⟩
  have hmap0 : Measure.map (fun γ ↦ γ ⟨0, left_mem_Icc.mpr zero_le_one⟩) η = Measure.dirac x := by
    change Measure.map (fun γ ↦ γ ⟨0, left_mem_Icc.mpr zero_le_one⟩) (Measure.dirac γ₀) = _
    rw [Measure.map_dirac' (ContinuousMap.measurable_eval _)]; simp [γ₀]
  have hmap1 : Measure.map (fun γ ↦ γ ⟨1, right_mem_Icc.mpr zero_le_one⟩) η = Measure.dirac y := by
    change Measure.map (fun γ ↦ γ ⟨1, right_mem_Icc.mpr zero_le_one⟩) (Measure.dirac γ₀) = _
    rw [Measure.map_dirac' (ContinuousMap.measurable_eval _)]; simp [γ₀]
  have hseg_comp : IsCompact (segment ℝ x y) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image (lipschitzWith_lineMap x y).continuous
  have hseg_meas : MeasurableSet (segment ℝ x y) := hseg_comp.isClosed.measurableSet
  have hseg_rect : TauCeti.CountablyRectifiable 1 (segment ℝ x y) := by
    let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
      fun u ↦ AffineMap.lineMap x y (u 0)
    have hg_lip : LipschitzWith (nndist x y * 1) g := (lipschitzWith_lineMap x y).comp
      (LipschitzWith.of_dist_le_mul fun u v ↦ by
        rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
        simpa [PiLp.sub_apply] using PiLp.norm_apply_le (u - v) (0 : Fin 1))
    have hsub : segment ℝ x y ⊆ range g := by
      rw [segment_eq_image_lineMap]
      rintro _ ⟨t, _, rfl⟩; exact ⟨EuclideanSpace.single (0 : Fin 1) t, by simp [g]⟩
    exact (TauCeti.CountablyRectifiable.of_lipschitzOnWith
      (A := univ) hg_lip.lipschitzOnWith).mono (by simpa using hsub)
  have hseg_H1_lt : μHE[1] (segment ℝ x y) < ⊤ := by
    have htot := variation_segmentVectorMeasure_univ x y
    rw [variation_segmentVectorMeasure, Measure.restrict_apply_univ] at htot
    rw [htot]; exact edist_lt_top x y
  have hfin_seg : IsFiniteMeasure (μHE[1].restrict (segment ℝ x y)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hseg_H1_lt⟩
  have hξ_int : Integrable ξ (μHE[1].restrict (segment ℝ x y)) := integrable_const _
  have hF_wd : F = (μHE[1].restrict (segment ℝ x y)).withDensityᵥ ξ := by
    ext B hB i
    have hcl_meas : Measurable (fun t : ℝ ↦ AffineMap.lineMap x y (max 0 (min 1 t))) :=
      ((lipschitzWith_lineMap x y).continuous.comp
        (continuous_const.max (continuous_const.min continuous_id))).measurable
    have hFB_eq : F B =
        (volume (Icc (0 : ℝ) 1 ∩ (AffineMap.lineMap x y) ⁻¹' B)).toReal • (y - x) := by
      rw [show F = curveVectorMeasure (AffineMap.lineMap x y) from segmentVectorMeasure_def x y,
        curveVectorMeasure_def, VectorMeasure.map_apply _ hcl_meas hB,
        withDensityᵥ_apply
          ((integrable_const (y - x)).congr (ae_of_all _ fun t ↦ (hderiv_lm t).symm))
          (hcl_meas hB), Measure.restrict_restrict (hcl_meas hB)]
      have hpre_eq : (fun t : ℝ ↦ AffineMap.lineMap x y (max 0 (min 1 t))) ⁻¹' B ∩ Icc (0 : ℝ) 1 =
          Icc (0 : ℝ) 1 ∩ (AffineMap.lineMap x y) ⁻¹' B := by
        ext t; simp only [mem_inter_iff, mem_preimage]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, by simpa [min_eq_right h2.2, max_eq_right h2.1] using h1⟩,
          fun ⟨h2, h1⟩ ↦ ⟨by simpa [min_eq_right h2.2, max_eq_right h2.1] using h1, h2⟩⟩
      rw [hpre_eq]; simp_rw [hderiv_lm]; rw [setIntegral_const]; rfl
    have hH1_B : μHE[1] (B ∩ segment ℝ x y) =
        ENNReal.ofReal ‖y - x‖ * volume (Icc (0 : ℝ) 1 ∩ (AffineMap.lineMap x y) ⁻¹' B) := by
      let oneE : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := 1
      have h1 := lintegral_variation_curveVectorMeasure_of_injOn
        (lipschitzWith_lineMap x y).lipschitzOnWith (AffineMap.lineMap_injective ℝ hxy).injOn
        (f := B.indicator oneE) (measurable_const.indicator hB)
      rw [← segmentVectorMeasure_def x y, variation_segmentVectorMeasure,
        show oneE = (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) from rfl,
        lintegral_indicator_one hB, Measure.restrict_apply hB] at h1
      rw [h1]; simp_rw [hderiv_lm]
      have hind_eq : (fun t : ℝ ↦ B.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞)
          (AffineMap.lineMap x y t) * ‖y - x‖ₑ) =
          ((AffineMap.lineMap x y) ⁻¹' B).indicator (fun _ ↦ ‖y - x‖ₑ) :=
        funext fun t ↦ by by_cases ht : AffineMap.lineMap x y t ∈ B <;> simp [ht]
      have hpre_lm : MeasurableSet ((AffineMap.lineMap x y : ℝ → EuclideanSpace ℝ (Fin 2)) ⁻¹' B) :=
        hB.preimage (lipschitzWith_lineMap x y).continuous.measurable
      rw [hind_eq, lintegral_indicator hpre_lm, Measure.restrict_restrict hpre_lm,
        inter_comm, setLIntegral_const, ← ofReal_norm]
    have hvec : F B = ((μHE[1].restrict (segment ℝ x y)).withDensityᵥ ξ) B := by
      rw [withDensityᵥ_apply hξ_int hB, hFB_eq]
      change _ = ∫ _ in B, (‖y - x‖⁻¹ : ℝ) • (y - x) ∂μHE[1].restrict (segment ℝ x y)
      rw [setIntegral_const, Measure.real, Measure.restrict_apply hB, hH1_B, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (norm_nonneg _), smul_smul]
      congr 1; field_simp [hnorm_pos.ne']
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hvec
  have hdens_ae : densitySupport1 F.variation =ᵐ[μHE[1]] segment ℝ x y := by
    have hdiff1 : μHE[1] (densitySupport1 F.variation \ segment ℝ x y) = 0 := by
      have hsub : densitySupport1 F.variation ⊆ segment ℝ x y := by
        intro z hz
        by_contra hz_not
        obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ :=
          Metric.isOpen_iff.mp hseg_comp.isClosed.isOpen_compl z hz_not
        have hev0 : ∀ᶠ r in 𝓝[>] (0 : ℝ),
            F.variation (Metric.ball z r) / ENNReal.ofReal (2 * r) = 0 := by
          refine Filter.eventually_of_mem (Ioo_mem_nhdsGT hr₀_pos) fun r hr ↦ ?_
          have hdisj : Metric.ball z r ∩ segment ℝ x y = ∅ := by
            ext w; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
            intro hw; exact hr₀_sub (Metric.ball_subset_ball hr.2.le hw)
          rw [variation_segmentVectorMeasure,
            Measure.restrict_apply Metric.isOpen_ball.measurableSet,
            hdisj, measure_empty, ENNReal.zero_div]
        have h0 : upperDensity1 F.variation z = 0 := by
          rw [upperDensity1_def, limsup_congr hev0, limsup_const]
        have hz_pos : 0 < upperDensity1 F.variation z := (mem_densitySupport1_iff _ _).mp hz
        rw [h0] at hz_pos
        exact lt_irrefl 0 hz_pos
      rw [sdiff_eq_empty.mpr hsub, measure_empty]
    have hdiff2 : μHE[1] (segment ℝ x y \ densitySupport1 F.variation) = 0 := by
      have hG := isH1Diffuse_restrict_compl_densitySupport1 F
      have hB_meas : MeasurableSet (segment ℝ x y \ densitySupport1 F.variation) :=
        hseg_meas.diff (measurableSet_densitySupport1 F.variation)
      have h0 := (isH1Diffuse_def _).mp hG _ hB_meas
        ((measure_mono sdiff_subset).trans_lt hseg_H1_lt)
      rw [VectorMeasure.variation_restrict (measurableSet_densitySupport1 F.variation).compl,
        Measure.restrict_apply hB_meas,
        show (segment ℝ x y \ densitySupport1 F.variation) ∩ (densitySupport1 F.variation)ᶜ =
          segment ℝ x y \ densitySupport1 F.variation by ext z; simp] at h0
      have h0' : (μHE[1].restrict (segment ℝ x y))
          (segment ℝ x y \ densitySupport1 F.variation) = 0 := by
        simpa [F, variation_segmentVectorMeasure] using h0
      rwa [Measure.restrict_apply hB_meas, inter_eq_left.mpr sdiff_subset] at h0'
    exact ae_eq_set.mpr ⟨hdiff1, hdiff2⟩
  refine ⟨hasDistDiv_segmentVectorMeasure x y, hsimple, by simp [η, hsimple], hmap0, hmap1,
    ?_, ?_, hseg_rect, hξ_int, hF_wd, hdens_ae⟩
  · intro φ hφm ⟨C, hC⟩
    rw [integral_dirac, ← hF_eq,
      integral_curveVectorMeasure_of_measurable hspeed.lipschitzOnWith hφm ⟨C, fun z _ ↦ hC z⟩]
  · intro B _; rw [lintegral_dirac, hF_eq]

/-- **Sharpness Counterexample 1 (Dropping `IsDivMeasureField` breaks Šilhavý).** On
$\mathbb{R}^2$, the nonzero Dirac vector measure $v \cdot \delta_0$ has bounded variation, does
not belong to $\mathcal{DM}^2(\mathbb{R}^2)$, and cannot be written as $(\mathcal{H}^1 \llcorner
S) \cdot \xi + F^\perp$ for any Borel set $S$, integrable $\xi$, and $\mathcal{H}^1$-diffuse
$F^\perp$. -/
theorem exists_not_silhavy_decomposable_dirac_fin2 :
    ∃ F : VectorMeasure (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)),
      F ≠ 0 ∧ VectorMeasure.HasBoundedVariation F ∧ ¬ IsDivMeasureField F ∧
        ∀ (S : Set (EuclideanSpace ℝ (Fin 2)))
          (ξ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
          (Fperp : VectorMeasure (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))),
          Integrable ξ (μHE[1].restrict S) → IsH1Diffuse Fperp →
          F ≠ (μHE[1].restrict S).withDensityᵥ ξ + Fperp := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let F : VectorMeasure (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
    VectorMeasure.dirac 0 e₀
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [e₀] at this
  have hF_ne : F ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun v : VectorMeasure _ _ ↦ v {0}) h0
    rw [VectorMeasure.dirac_apply_of_mem (measurableSet_singleton 0) (mem_singleton 0)] at hval
    exact he₀_ne hval
  have hF_bv : VectorMeasure.HasBoundedVariation F := by
    rw [VectorMeasure.hasBoundedVariation_iff_isFiniteMeasure_variation]
    refine ⟨?_⟩
    rw [VectorMeasure.variation_dirac, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem
      (mem_univ 0), mul_one]
    exact eNorm_lt_top
  have hnot_silhavy : ∀ (S : Set (EuclideanSpace ℝ (Fin 2)))
      (ξ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (Fperp : VectorMeasure (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))),
      Integrable ξ (μHE[1].restrict S) → IsH1Diffuse Fperp →
      F ≠ (μHE[1].restrict S).withDensityᵥ ξ + Fperp := by
    intro S ξ Fperp hξ hdiff hEq
    have h0_H1 : μHE[1] ({0} : Set (EuclideanSpace ℝ (Fin 2))) = 0 :=
      euclideanHausdorffMeasure_singleton_zero 0
    have hFperp0 : Fperp {0} = 0 :=
      (isH1Diffuse_iff_apply_eq_zero Fperp).mp hdiff {0} (measurableSet_singleton 0)
        (h0_H1.symm ▸ ENNReal.zero_lt_top)
    have hwd0 : (μHE[1].restrict S).withDensityᵥ ξ {0} = 0 := by
      rw [withDensityᵥ_apply hξ (measurableSet_singleton 0), Measure.restrict_eq_zero.mpr
        (nonpos_iff_eq_zero.mp ((Measure.restrict_le_self _).trans_eq h0_H1)),
        integral_zero_measure]
    have hval := congrArg (fun v : VectorMeasure _ _ ↦ v {0}) hEq
    rw [VectorMeasure.dirac_apply_of_mem (measurableSet_singleton 0) (mem_singleton 0),
      add_apply, hwd0, hFperp0, add_zero] at hval
    exact he₀_ne hval
  have hnot_div : ¬ IsDivMeasureField F := by
    intro hdiv
    obtain ⟨μp, μm, hdist⟩ := (isDivMeasureField_iff_exists_hasDistDiv F).mp hdiv
    have hfin_p := hdist.isFiniteMeasure_pos
    have hfin_m := hdist.isFiniteMeasure_neg
    let M : ℝ := (μp univ).toReal + (μm univ).toReal
    obtain ⟨k, hk⟩ := exists_nat_gt (2 * M)
    let k' : ℕ := max k 1
    have hk'_gt : 2 * M < (k' : ℝ) := hk.trans_le (Nat.cast_le.mpr (le_max_left k 1))
    have hk'_pos : (0 : ℝ) < k' :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right k 1))
    let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) :=
      { rIn := 1 / (k' : ℝ), rOut := 2 / (k' : ℝ),
        rIn_pos := div_pos zero_lt_one hk'_pos,
        rIn_lt_rOut := div_lt_div_of_pos_right one_lt_two hk'_pos }
    let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ χ x * p₀ x
    have hφ_cd : ContDiff ℝ 1 φ := χ.contDiff.mul p₀.contDiff
    have hφ_cs : HasCompactSupport φ := χ.hasCompactSupport.mul_right
    have hgrad0 : gradient φ 0 = e₀ := by
      have hev : φ =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin 2))] p₀ := by
        filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) χ.rIn_pos] with x hx
        simp [φ, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)]
      rw [hev.gradient_eq]
      have hp₀_eq : (p₀ : EuclideanSpace ℝ (Fin 2) → ℝ) =
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e₀ :
            EuclideanSpace ℝ (Fin 2) → ℝ) := by
        funext x
        simp [p₀, e₀, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
      rw [hp₀_eq]
      exact (hasGradientAt_iff_hasFDerivAt.mpr
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e₀).hasFDerivAt).gradient
    have hbound : ∀ x, |φ x| ≤ 2 / (k' : ℝ) := fun x ↦ by
      by_cases hx : ‖x‖ ≤ 2 / (k' : ℝ)
      · have hχ_le : |χ x| ≤ 1 := by rw [abs_of_nonneg χ.nonneg]; exact χ.le_one
        have hp₀_le : |p₀ x| ≤ ‖x‖ := PiLp.norm_apply_le x 0
        calc |φ x| = |χ x| * |p₀ x| := abs_mul _ _
          _ ≤ 1 * ‖x‖ := mul_le_mul hχ_le hp₀_le (abs_nonneg _) zero_le_one
          _ ≤ 2 / (k' : ℝ) := by linarith
      · push Not at hx
        have hχ0 : χ x = 0 := χ.zero_of_le_dist (by simpa [χ, dist_zero_right] using hx.le)
        simp only [φ, hχ0, zero_mul, abs_zero]
        positivity
    have hint_bd : ∀ (μ : Measure (EuclideanSpace ℝ (Fin 2))), IsFiniteMeasure μ →
        |∫ x, φ x ∂μ| ≤ (2 / (k' : ℝ)) * (μ univ).toReal := fun μ _ ↦ by
      calc |∫ x, φ x ∂μ| = ‖∫ x, φ x ∂μ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ x, ‖φ x‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : EuclideanSpace ℝ (Fin 2), (2 / (k' : ℝ)) ∂μ :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
              (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hbound x)
        _ = (2 / (k' : ℝ)) * (μ univ).toReal := by
            rw [integral_const, smul_eq_mul, Measure.real, mul_comm]
    have heq := hdist.integral_gradient_eq hφ_cd hφ_cs
    have hLHS : -(∫ᵛ x, gradient φ x ∂[innerSL ℝ; F]) = -1 := by
      have hdir : ∫ᵛ x, gradient φ x ∂[innerSL ℝ; F] = ⟪gradient φ 0, e₀⟫_ℝ := by
        rw [show F = VectorMeasure.dirac 0 e₀ from rfl, VectorMeasure.integral_dirac]; rfl
      rw [hdir, hgrad0]; simp [e₀]
    rw [hLHS] at heq
    have h1 : (1 : ℝ) ≤ (2 / (k' : ℝ)) * M := by
      have hneg := congrArg abs heq
      have hRHS : |∫ x, φ x ∂μp - ∫ x, φ x ∂μm| ≤ (2 / (k' : ℝ)) * M :=
        (abs_sub _ _).trans
          ((add_le_add (hint_bd μp hfin_p) (hint_bd μm hfin_m)).trans_eq (by ring))
      simpa using hneg.le.trans hRHS
    have h2 : (2 / (k' : ℝ)) * M < 1 := by
      rw [div_mul_eq_mul_div, div_lt_one hk'_pos]; exact hk'_gt
    linarith
  exact ⟨F, hF_ne, hF_bv, hnot_div, hnot_silhavy⟩

/-- **Sharpness Counterexample 2 (Nonzero solenoidal component is forced in Smirnov).** On
$\mathbb{R}^2$, the triangular circulation loop $F$ satisfies $F \neq 0$ and
$\mathrm{div}(F) = 0$, so in any Smirnov decomposition $F = F_0 + G$ into a solenoidal field
$F_0$ and an acyclic field $G$ with $\mathrm{div}(G) = 0 - 0$ represented by a measure $\eta$ on
curves with zero initial marginal, necessarily $G = 0$ and $F_0 = F \neq 0$. -/
theorem exists_nonzero_solenoidal_loop_smirnov_forced_fin2 :
    ∃ F : VectorMeasure (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)),
      F ≠ 0 ∧ HasDistDiv F 0 0 ∧
        ∀ (F₀ G : VectorMeasure (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
          (η : Measure C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2))),
          F = F₀ + G →
          Measure.map (fun γ ↦ γ ⟨0, left_mem_Icc.mpr zero_le_one⟩) η = 0 →
          (∀ B : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet B →
            G.variation B = ∫⁻ γ, (curveVectorMeasure (clampUnitCurve γ)).variation B ∂η) →
          G = 0 ∧ F₀ = F ∧ F₀ ≠ 0 := by
  obtain ⟨F, hF_ne, hF_div⟩ := exists_nonzero_zero_div_triangle_loop
  refine ⟨F, hF_ne, hF_div, fun F₀ G η hFG hmap0 hvar ↦ ?_⟩
  have hη0 : η = 0 := by
    rw [← Measure.measure_univ_eq_zero]
    have h := congrArg (fun m : Measure (EuclideanSpace ℝ (Fin 2)) ↦ m univ) hmap0
    rwa [Measure.map_apply (ContinuousMap.measurable_eval _) MeasurableSet.univ, preimage_univ] at h
  have hG0 : G = 0 := by
    rw [← VectorMeasure.variation_eq_zero, ← Measure.measure_univ_eq_zero,
      hvar univ MeasurableSet.univ, hη0, lintegral_zero_measure]
  subst hG0; rw [add_zero] at hFG; exact ⟨rfl, hFG.symm, hFG ▸ hF_ne⟩

end BaseCasesAndSharpness

end MeasureTheory
