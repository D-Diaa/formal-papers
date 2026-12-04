module

public import PaperLib.MeasureTheory.OptimalTransport.CouplingInterop.CouplingMongeBridge
public import PaperLib.MeasureTheory.OptimalTransport.KantorovichPotential
public import PaperLib.MeasureTheory.OptimalTransport.SlicedWasserstein
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.MeasureTheory.OptimalTransport.CTransform.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Duality.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Duality.Certificate
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Interoperability Bridge for Kantorovich Potentials, Dual Certificates, and Sliced Wasserstein

Canonical cross-stack interoperability layer connecting
`MeasureTheory.IsOneWassersteinKantorovichPotential`, `TauCeti.DualFeasible`,
`TauCeti.kantorovichDualValue`, `TauCeti.cTransform`, `TauCeti.contactSet`,
`TauCeti.IsDualCertificate`, Lipschitz Wasserstein pushforwards, and projected/sliced/max-sliced
Wasserstein distances (`MeasureTheory.projectedWassersteinEDist`,
`MeasureTheory.slicedWassersteinEDist`, `MeasureTheory.maxSlicedWassersteinEDist`):

1. **Kantorovich potential and `c`-transform adapters**:
   - `kantorovichDualValue_neg_eq_sub`, `dualFeasible_edist_neg_iff_lipschitzWith_one`,
     `kantorovichPotential_to_dualFeasible`, and
     `isOneWassersteinKantorovichPotential_iff_dualFeasible` bridge
     `MeasureTheory.IsOneWassersteinKantorovichPotential` with `TauCeti.DualFeasible` and
     `TauCeti.kantorovichDualValue`.
   - `dualFeasible_iff_le_cTransform`, `dualFeasible_iff_le_cTransformSymm`,
     `cTransform_dist_eq_neg_of_lipschitzWith_one`, `cTransform_dist_eq_neg_iff_lipschitzWith_one`,
     `isCConcave_dist_of_lipschitzWith_one`, `cSuperdifferential_dist_eq_contactSet_neg`, and
     real-valued `c`-transform feasibility (`dualFeasible_real_cTransform`,
     `dualFeasible_real_cTransformSymm`).
2. **Weak duality and complementary-slackness optimality criteria**:
   - `weakDuality_kantorovichPotential_le` and finite-first-moment `toReal` bounds.
   - `isDualCertificate_of_dualFeasible_ae_contact`,
     `isOptimalCoupling_of_dualFeasible_ae_contact`, `ae_mem_contactSet_of_dualFeasible_eq`,
     `ae_mem_contactSet_iff_kantorovichDualValue_eq`, and the exact `1`-Wasserstein potential
     characterizations `isOneWassersteinKantorovichPotential_iff_ae_mem_contactSet`,
     `isOneWassersteinKantorovichPotential_iff_dualFeasible_ae_mem_contactSet`, and
     `isOneWassersteinKantorovichPotential_iff_ae_mem_cSuperdifferential`.
3. **Lipschitz pushforward and Kantorovich–Rubinstein pullback**:
   - `pushforward_lipschitz_wasserstein_le`,
     `projectedWassersteinEDist_le_wassersteinEDist_of_lipschitzOne`, and
     `projectedWassersteinEDist_continuousLinearMap_le`.
   - `kantorovichDualValue_map_eq_comp` and Kantorovich–Rubinstein pullback bounds along Lipschitz
     maps.
4. **Sliced Wasserstein vs. ambient Wasserstein comparison bounds**:
   - `slicedWasserstein_le_wasserstein_bridge` and uniform `K`-Lipschitz slice bounds.
   - Hilbert-space orthogonal-projection and unit-ball inner-product slice bounds
     (`projectedWassersteinEDist_orthogonalProjection_le`,
     `projectedWassersteinEDist_starProjection_le`,
     `slicedWassersteinEDist_inner_le_maxSliced_le_wasserstein`,
     `slicedWassersteinEDist_orthogonalProjection_le`).
5. **Non-vacuity and sharpness witnesses**:
   - Concrete witness on `ℝ` (`δ₀, δ₁`, `f x = -x`) exhibiting dual feasibility, exact
     `c`-transform `-f`, dual attainment `1`, and `contactSet` optimality of `δ_{(0, 1)}`.
   - Concrete witness on `EuclideanSpace ℝ (Fin 2)` exhibiting strict inequality
     `slicedWassersteinEDist 1 < wassersteinEDist 1` under orthogonal projection onto the first
     coordinate axis.

## Main declarations

* `kantorovichPotential_to_dualFeasible`, `isOneWassersteinKantorovichPotential_iff_dualFeasible`
* `dualFeasible_iff_le_cTransform`, `cTransform_dist_eq_neg_of_lipschitzWith_one`
* `weakDuality_kantorovichPotential_le`, `isOptimalCoupling_of_dualFeasible_ae_contact`
* `ae_mem_contactSet_of_dualFeasible_eq`,
  `isOneWassersteinKantorovichPotential_iff_ae_mem_contactSet`
* `pushforward_lipschitz_wasserstein_le`, `kantorovichDualValue_map_eq_comp`
* `slicedWasserstein_le_wasserstein_bridge`, `projectedWassersteinEDist_orthogonalProjection_le`
* `slicedWassersteinEDist_inner_le_maxSliced_le_wasserstein`,
  `slicedWassersteinEDist_orthogonalProjection_le`
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory.OptimalTransport.CouplingInterop

/-! ### 1. Kantorovich potential and `c`-transform duality adapters -/

section KantorovichPotentialDuality

/-- Evaluating `TauCeti.kantorovichDualValue` at the negated pair `(f, -f)` produces the
Kantorovich–Rubinstein expectation difference `∫ f dμ - ∫ f dν`. -/
theorem kantorovichDualValue_neg_eq_sub {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) (f : X → ℝ) :
    TauCeti.kantorovichDualValue μ ν f (-f) = ∫ x, f x ∂μ - ∫ y, f y ∂ν := by
  rw [TauCeti.kantorovichDualValue_def]
  simp only [Pi.neg_apply, integral_neg, sub_eq_add_neg]

/-- On a pseudo-extended-metric space, the negated pair `(f, -f)` is dual feasible for the
extended-distance cost `edist` if and only if `f` is `1`-Lipschitz. -/
theorem dualFeasible_edist_neg_iff_lipschitzWith_one {X : Type*} [PseudoEMetricSpace X]
    {f : X → ℝ} :
    TauCeti.DualFeasible (fun z : X × X ↦ (edist z.1 z.2 : EReal)) f (-f) ↔
      LipschitzWith 1 f := by
  rw [TauCeti.dualFeasible_iff_ofReal_add_le]
  constructor
  · intro h x y
    rw [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq]
    rcases le_total (f y) (f x) with hxy | hyx
    · rw [abs_of_nonneg (sub_nonneg.2 hxy)]
      simpa [Pi.neg_apply, sub_eq_add_neg] using h x y
    · rw [abs_of_nonpos (sub_nonpos.2 hyx), neg_sub]
      simpa [Pi.neg_apply, sub_eq_add_neg, edist_comm] using h y x
  · intro h x y
    calc
      ENNReal.ofReal (f x + (-f) y)
          ≤ ENNReal.ofReal |f x - f y| := by
            rw [Pi.neg_apply, ← sub_eq_add_neg]
            exact ENNReal.ofReal_le_ofReal (le_abs_self _)
      _ = edist (f x) (f y) := by rw [edist_dist, Real.dist_eq]
      _ ≤ edist x y := by simpa only [ENNReal.coe_one, one_mul] using h x y

/-- Every `1`-Wasserstein Kantorovich potential `f` induces a dual-feasible pair `(f, -f)` for
`edist` whose `TauCeti.kantorovichDualValue` equals `(TauCeti.wassersteinEDist 1 μ ν).toReal`. -/
theorem kantorovichPotential_to_dualFeasible {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {μ ν : Measure X} {f : X → ℝ}
    (hf : MeasureTheory.IsOneWassersteinKantorovichPotential μ ν f) :
    TauCeti.DualFeasible (fun z : X × X ↦ (edist z.1 z.2 : EReal)) f (-f) ∧
      TauCeti.kantorovichDualValue μ ν f (-f) = (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  rw [MeasureTheory.isOneWassersteinKantorovichPotential_iff] at hf
  exact ⟨dualFeasible_edist_neg_iff_lipschitzWith_one.2 hf.1, by
    rw [kantorovichDualValue_neg_eq_sub, hf.2]⟩

/-- Bidirectional characterization of `MeasureTheory.IsOneWassersteinKantorovichPotential` in terms
of `TauCeti.DualFeasible` and `TauCeti.kantorovichDualValue`. -/
theorem isOneWassersteinKantorovichPotential_iff_dualFeasible {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {μ ν : Measure X} {f : X → ℝ} :
    MeasureTheory.IsOneWassersteinKantorovichPotential μ ν f ↔
      TauCeti.DualFeasible (fun z : X × X ↦ (edist z.1 z.2 : EReal)) f (-f) ∧
        TauCeti.kantorovichDualValue μ ν f (-f) = (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  rw [MeasureTheory.isOneWassersteinKantorovichPotential_iff,
    dualFeasible_edist_neg_iff_lipschitzWith_one, kantorovichDualValue_neg_eq_sub]

/-- For a nonnegative real cost `c : X × Y → ℝ`, `(φ, ψ)` is dual feasible for
`ENNReal.ofReal ∘ c` if and only if `ψ` is bounded pointwise by the `c`-transform of `φ`. -/
theorem dualFeasible_iff_le_cTransform {X Y : Type*} {c : X × Y → ℝ}
    (hc : ∀ z, 0 ≤ c z) (φ : X → ℝ) (ψ : Y → ℝ) :
    TauCeti.DualFeasible (fun z ↦ (ENNReal.ofReal (c z) : EReal)) φ ψ ↔
      ∀ y, (ψ y : EReal) ≤ TauCeti.cTransform c (fun x ↦ (φ x : EReal)) y := by
  rw [TauCeti.dualFeasible_ofReal_iff hc φ ψ]
  have hle : (∀ y, (ψ y : EReal) ≤ TauCeti.cTransform c (fun x ↦ (φ x : EReal)) y) ↔
      (fun y ↦ (ψ y : EReal)) ≤ TauCeti.cTransform c (fun x ↦ (φ x : EReal)) := Iff.rfl
  rw [hle, TauCeti.le_cTransform_iff]
  constructor <;> intro h x y
  · exact_mod_cast h x y
  · exact_mod_cast h x y

/-- Symmetric counterpart of `dualFeasible_iff_le_cTransform`: `(φ, ψ)` is dual feasible for a
nonnegative real cost `c` if and only if `φ` is bounded pointwise by `cTransformSymm c ψ`. -/
theorem dualFeasible_iff_le_cTransformSymm {X Y : Type*} {c : X × Y → ℝ}
    (hc : ∀ z, 0 ≤ c z) (φ : X → ℝ) (ψ : Y → ℝ) :
    TauCeti.DualFeasible (fun z ↦ (ENNReal.ofReal (c z) : EReal)) φ ψ ↔
      ∀ x, (φ x : EReal) ≤ TauCeti.cTransformSymm c (fun y ↦ (ψ y : EReal)) x := by
  rw [TauCeti.dualFeasible_ofReal_iff hc φ ψ]
  have hle : (∀ x, (φ x : EReal) ≤ TauCeti.cTransformSymm c (fun y ↦ (ψ y : EReal)) x) ↔
      (fun x ↦ (φ x : EReal)) ≤ TauCeti.cTransformSymm c (fun y ↦ (ψ y : EReal)) := Iff.rfl
  rw [hle, TauCeti.le_cTransformSymm_iff]
  constructor <;> intro h x y
  · exact_mod_cast h x y
  · exact_mod_cast h x y

/-- For a `1`-Lipschitz real function `f` on a pseudometric space, the `dist`-transform of `f`
coincides pointwise with `-f`. -/
theorem cTransform_dist_eq_neg_of_lipschitzWith_one {X : Type*} [PseudoMetricSpace X]
    {f : X → ℝ} (hf : LipschitzWith 1 f) (y : X) :
    TauCeti.cTransform (fun z : X × X ↦ dist z.1 z.2) (fun x ↦ (f x : EReal)) y =
      (-f y : EReal) := by
  refine le_antisymm ?_ ?_
  · calc
      TauCeti.cTransform (fun z : X × X ↦ dist z.1 z.2) (fun x ↦ (f x : EReal)) y
          ≤ (dist y y : EReal) - (f y : EReal) :=
        TauCeti.cTransform_le (fun z : X × X ↦ dist z.1 z.2) (fun x ↦ (f x : EReal)) y y
      _ = (-f y : EReal) := by
        rw [dist_self]
        norm_cast
        ring
  · refine TauCeti.le_cTransform fun x ↦ ?_
    have hxy : f x - f y ≤ dist x y := by
      have h := hf.dist_le_mul x y
      rw [Real.dist_eq, NNReal.coe_one, one_mul] at h
      exact (le_abs_self _).trans h
    have hsub : -f y ≤ dist x y - f x := by linarith
    exact_mod_cast hsub

/-- A real function `f` on a pseudometric space is `1`-Lipschitz if and only if its
`dist`-transform equals `-f` everywhere. -/
theorem cTransform_dist_eq_neg_iff_lipschitzWith_one {X : Type*} [PseudoMetricSpace X]
    {f : X → ℝ} :
    (∀ y, TauCeti.cTransform (fun z : X × X ↦ dist z.1 z.2) (fun x ↦ (f x : EReal)) y =
      (-f y : EReal)) ↔ LipschitzWith 1 f := by
  refine ⟨fun h ↦ ?_, fun hf ↦ cTransform_dist_eq_neg_of_lipschitzWith_one hf⟩
  rw [← dualFeasible_edist_neg_iff_lipschitzWith_one]
  have hed : (fun z : X × X ↦ (edist z.1 z.2 : EReal)) =
      fun z : X × X ↦ (ENNReal.ofReal (dist z.1 z.2) : EReal) := by
    funext z
    rw [edist_dist]
  rw [hed, dualFeasible_iff_le_cTransform (fun z ↦ dist_nonneg)]
  intro y
  rw [h y, Pi.neg_apply, EReal.coe_neg]

/-- Every `1`-Lipschitz real function on a pseudometric space is `dist`-concave. -/
theorem isCConcave_dist_of_lipschitzWith_one {X : Type*} [PseudoMetricSpace X]
    {f : X → ℝ} (hf : LipschitzWith 1 f) :
    TauCeti.IsCConcave (fun z : X × X ↦ dist z.1 z.2) (fun x ↦ (f x : EReal)) := by
  rw [TauCeti.isCConcave_iff]
  funext x
  have h1 : TauCeti.cTransform (fun z : X × X ↦ dist z.1 z.2) (fun u ↦ (f u : EReal)) =
      fun y ↦ (((-f) y : ℝ) : EReal) := by
    funext y
    rw [cTransform_dist_eq_neg_of_lipschitzWith_one hf y, Pi.neg_apply, EReal.coe_neg]
  have hsymm : (fun p : X × X ↦ dist p.2 p.1) = fun p : X × X ↦ dist p.1 p.2 := by
    funext p
    exact dist_comm p.2 p.1
  rw [h1, TauCeti.cTransformSymm_eq_cTransform, hsymm]
  have h2 := cTransform_dist_eq_neg_of_lipschitzWith_one hf.neg x
  rw [h2, Pi.neg_apply, EReal.coe_neg, neg_neg]

/-- For a `1`-Lipschitz real function `f`, the `dist`-superdifferential of `f` coincides with the
contact set of `(f, -f)`. -/
theorem cSuperdifferential_dist_eq_contactSet_neg {X : Type*} [PseudoMetricSpace X]
    {f : X → ℝ} (hf : LipschitzWith 1 f) :
    TauCeti.cSuperdifferential (fun z : X × X ↦ dist z.1 z.2) (fun x ↦ (f x : EReal)) =
      TauCeti.contactSet (fun z : X × X ↦ dist z.1 z.2)
        (fun x ↦ (f x : EReal)) (fun y ↦ (-f y : EReal)) := by
  rw [TauCeti.cSuperdifferential_def]
  have hct : TauCeti.cTransform (fun z : X × X ↦ dist z.1 z.2) (fun x ↦ (f x : EReal)) =
      fun y ↦ (-f y : EReal) := funext (cTransform_dist_eq_neg_of_lipschitzWith_one hf)
  rw [hct]

/-- Real-valued `c`-transform dual feasibility: whenever `c ≥ 0` and each fiber
`x ↦ c (x, y) - φ x` is bounded below, the pair `(φ, y ↦ ⨅ x, (c (x, y) - φ x))` is dual
feasible for `ENNReal.ofReal ∘ c`. -/
theorem dualFeasible_real_cTransform {X Y : Type*} {c : X × Y → ℝ}
    (hc : ∀ z, 0 ≤ c z) (φ : X → ℝ)
    (hbdd : ∀ y, BddBelow (Set.range fun x ↦ c (x, y) - φ x)) :
    TauCeti.DualFeasible (fun z ↦ (ENNReal.ofReal (c z) : EReal))
      φ (fun y ↦ ⨅ x, (c (x, y) - φ x)) := by
  rw [TauCeti.dualFeasible_ofReal_iff hc]
  intro x y
  have hle : (⨅ x', (c (x', y) - φ x')) ≤ c (x, y) - φ x := ciInf_le (hbdd y) x
  linarith

/-- Symmetric real-valued `c`-transform dual feasibility: whenever `c ≥ 0` and each fiber
`y ↦ c (x, y) - ψ y` is bounded below, `(x ↦ ⨅ y, (c (x, y) - ψ y), ψ)` is dual feasible for
`ENNReal.ofReal ∘ c`. -/
theorem dualFeasible_real_cTransformSymm {X Y : Type*} {c : X × Y → ℝ}
    (hc : ∀ z, 0 ≤ c z) (ψ : Y → ℝ)
    (hbdd : ∀ x, BddBelow (Set.range fun y ↦ c (x, y) - ψ y)) :
    TauCeti.DualFeasible (fun z ↦ (ENNReal.ofReal (c z) : EReal))
      (fun x ↦ ⨅ y, (c (x, y) - ψ y)) ψ := by
  rw [TauCeti.dualFeasible_ofReal_iff hc]
  intro x y
  have hle : (⨅ y', (c (x, y') - ψ y')) ≤ c (x, y) - ψ y := ciInf_le (hbdd x) y
  linarith

end KantorovichPotentialDuality

/-! ### 2. Weak duality and complementary-slackness optimality criteria -/

section WeakDualityAndComplementarySlackness

/-- Coupling-level weak duality for `1`-Lipschitz potentials: `ENNReal.ofReal` of the dual value
at `(f, -f)` is bounded above by the expected `edist` cost of any coupling `π` of `(μ, ν)`. -/
theorem ofReal_kantorovichDualValue_neg_le_lintegral_edist {X : Type*}
    [PseudoEMetricSpace X] [MeasurableSpace X] {μ ν : Measure X} {π : Measure (X × X)}
    {f : X → ℝ} (hf : LipschitzWith 1 f) (hμ : Integrable f μ) (hν : Integrable f ν)
    (hπ : TauCeti.IsCoupling π μ ν) :
    ENNReal.ofReal (TauCeti.kantorovichDualValue μ ν f (-f)) ≤ ∫⁻ z, edist z.1 z.2 ∂π :=
  (dualFeasible_edist_neg_iff_lipschitzWith_one.2 hf).ofReal_kantorovichDualValue_le_lintegral
    hμ hν.neg hπ

/-- Wasserstein-level weak duality for `1`-Lipschitz potentials: `ENNReal.ofReal` of the dual
value at `(f, -f)` is bounded above by `TauCeti.wassersteinEDist 1 μ ν`. -/
theorem ofReal_kantorovichDualValue_neg_le_wassersteinEDist_one {X : Type*}
    [PseudoEMetricSpace X] [MeasurableSpace X] {μ ν : Measure X} {f : X → ℝ}
    (hf : LipschitzWith 1 f) (hμ : Integrable f μ) (hν : Integrable f ν) :
    ENNReal.ofReal (TauCeti.kantorovichDualValue μ ν f (-f)) ≤
      TauCeti.wassersteinEDist 1 μ ν := by
  rw [kantorovichDualValue_neg_eq_sub]
  exact TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hf hμ hν

/-- Combined weak duality for a `1`-Lipschitz potential `f` and a coupling `π` of `(μ, ν)`:
`ENNReal.ofReal (kantorovichDualValue μ ν f (-f))` is bounded above by both the coupling cost
`∫⁻ z, edist z.1 z.2 ∂π` and `TauCeti.wassersteinEDist 1 μ ν`. -/
theorem weakDuality_kantorovichPotential_le {X : Type*} [PseudoEMetricSpace X]
    [MeasurableSpace X] {μ ν : Measure X} {π : Measure (X × X)} {f : X → ℝ}
    (hf : LipschitzWith 1 f) (hμ : Integrable f μ) (hν : Integrable f ν)
    (hπ : TauCeti.IsCoupling π μ ν) :
    ENNReal.ofReal (TauCeti.kantorovichDualValue μ ν f (-f)) ≤ ∫⁻ z, edist z.1 z.2 ∂π ∧
      ENNReal.ofReal (TauCeti.kantorovichDualValue μ ν f (-f)) ≤
        TauCeti.wassersteinEDist 1 μ ν :=
  ⟨ofReal_kantorovichDualValue_neg_le_lintegral_edist hf hμ hν hπ,
    ofReal_kantorovichDualValue_neg_le_wassersteinEDist_one hf hμ hν⟩

/-- Real-valued weak duality when `TauCeti.wassersteinEDist 1 μ ν ≠ ⊤`. -/
theorem kantorovichDualValue_neg_le_toReal_wassersteinEDist_one {X : Type*}
    [PseudoEMetricSpace X] [MeasurableSpace X] {μ ν : Measure X} {f : X → ℝ}
    (hf : LipschitzWith 1 f) (hμ : Integrable f μ) (hν : Integrable f ν)
    (hfin : TauCeti.wassersteinEDist 1 μ ν ≠ ⊤) :
    TauCeti.kantorovichDualValue μ ν f (-f) ≤ (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  have hle := ofReal_kantorovichDualValue_neg_le_wassersteinEDist_one hf hμ hν
  exact ENNReal.ofReal_le_iff_le_toReal hfin |>.1 hle

/-- Finite-first-moment weak duality corollary on a second-countable pseudometric space with
measurable open sets: every `1`-Lipschitz function has dual value at most
`(TauCeti.wassersteinEDist 1 μ ν).toReal`. -/
theorem kantorovichDualValue_neg_le_toReal_wassersteinEDist_one_of_hasFiniteMoment
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : TauCeti.HasFiniteMoment 1 μ)
    (hν : TauCeti.HasFiniteMoment 1 ν) {f : X → ℝ} (hf : LipschitzWith 1 f) :
    TauCeti.kantorovichDualValue μ ν f (-f) ≤ (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  have hfin : TauCeti.wassersteinEDist 1 μ ν ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hμ).1 hν
  exact kantorovichDualValue_neg_le_toReal_wassersteinEDist_one hf
    (hμ.integrable_of_lipschitzWith hf) (hν.integrable_of_lipschitzWith hf) hfin

/-- Constructing a `TauCeti.IsDualCertificate` for `ENNReal.ofReal ∘ c` from dual feasibility and
almost-everywhere membership in `TauCeti.contactSet`. -/
theorem isDualCertificate_of_dualFeasible_ae_contact {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {c : X × Y → ℝ} (hc : ∀ z, 0 ≤ c z) {μ : Measure X} {ν : Measure Y}
    {π : Measure (X × Y)} {φ : X → ℝ} {ψ : Y → ℝ}
    (hfeas : TauCeti.DualFeasible (fun z ↦ (ENNReal.ofReal (c z) : EReal)) φ ψ)
    (hφ : Integrable φ μ) (hψ : Integrable ψ ν) (hπ : TauCeti.IsCoupling π μ ν)
    (hae : ∀ᵐ z ∂π, z ∈ TauCeti.contactSet c (fun x ↦ (φ x : EReal)) (fun y ↦ (ψ y : EReal))) :
    TauCeti.IsDualCertificate (fun z ↦ ENNReal.ofReal (c z)) π μ ν φ ψ where
  toIsCoupling := hπ
  dualFeasible := hfeas
  integrable_left := hφ
  integrable_right := hψ
  ae_mem_dualContactSet := by
    rw [TauCeti.dualContactSet_ofReal hc φ ψ]
    exact hae

/-- Sufficient complementary-slackness criterion: if `(φ, ψ)` is dual feasible for a nonnegative
real cost `c` and `π` concentrates almost everywhere on `TauCeti.contactSet c φ ψ`, then `π` is an
optimal coupling for `ENNReal.ofReal ∘ c` and strong duality holds with value
`ENNReal.ofReal (kantorovichDualValue μ ν φ ψ)`. -/
theorem isOptimalCoupling_of_dualFeasible_ae_contact {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {c : X × Y → ℝ} (hc : ∀ z, 0 ≤ c z) {μ : Measure X} {ν : Measure Y}
    {π : Measure (X × Y)} {φ : X → ℝ} {ψ : Y → ℝ}
    (hfeas : TauCeti.DualFeasible (fun z ↦ (ENNReal.ofReal (c z) : EReal)) φ ψ)
    (hφ : Integrable φ μ) (hψ : Integrable ψ ν) (hπ : TauCeti.IsCoupling π μ ν)
    (hae : ∀ᵐ z ∂π, z ∈ TauCeti.contactSet c (fun x ↦ (φ x : EReal)) (fun y ↦ (ψ y : EReal))) :
    TauCeti.IsOptimalCoupling (fun z ↦ ENNReal.ofReal (c z)) π μ ν ∧
      ENNReal.ofReal (TauCeti.kantorovichDualValue μ ν φ ψ) =
        TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z)) μ ν := by
  have hcert := isDualCertificate_of_dualFeasible_ae_contact hc hfeas hφ hψ hπ hae
  exact ⟨hcert.isOptimalCoupling, hcert.transportCost_eq.symm⟩

/-- Necessary complementary-slackness criterion: if `c ≥ 0` is `π`-integrable, `(φ, ψ)` is dual
feasible for `ENNReal.ofReal ∘ c`, and the dual value equals
`(∫⁻ z, ENNReal.ofReal (c z) ∂π).toReal`, then `π` concentrates almost everywhere on
`TauCeti.contactSet c φ ψ`. -/
theorem ae_mem_contactSet_of_dualFeasible_eq {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {c : X × Y → ℝ} (hc : ∀ z, 0 ≤ c z) {μ : Measure X} {ν : Measure Y}
    {π : Measure (X × Y)} {φ : X → ℝ} {ψ : Y → ℝ} (hc_int : Integrable c π)
    (hfeas : TauCeti.DualFeasible (fun z ↦ (ENNReal.ofReal (c z) : EReal)) φ ψ)
    (hφ : Integrable φ μ) (hψ : Integrable ψ ν) (hπ : TauCeti.IsCoupling π μ ν)
    (heq : TauCeti.kantorovichDualValue μ ν φ ψ =
      (∫⁻ z, ENNReal.ofReal (c z) ∂π).toReal) :
    ∀ᵐ z ∂π, z ∈ TauCeti.contactSet c (fun x ↦ (φ x : EReal)) (fun y ↦ (ψ y : EReal)) := by
  have hc_aem : AEMeasurable (fun z ↦ ENNReal.ofReal (c z)) π :=
    ENNReal.measurable_ofReal.comp_aemeasurable hc_int.aemeasurable
  have hc_ne_top : ∫⁻ z, ENNReal.ofReal (c z) ∂π ≠ ⊤ := by
    have hle : ∫⁻ z, ENNReal.ofReal (c z) ∂π ≤ ∫⁻ z, ‖c z‖ₑ ∂π := by
      refine lintegral_mono fun z ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    exact ne_top_of_le_ne_top hc_int.2.ne hle
  have hcert : TauCeti.IsDualCertificate (fun z ↦ ENNReal.ofReal (c z)) π μ ν φ ψ :=
    (TauCeti.isDualCertificate_iff hc_aem hπ hfeas hφ hψ).2 ⟨hc_ne_top, heq.symm.le⟩
  have hae := hcert.ae_mem_dualContactSet
  rwa [TauCeti.dualContactSet_ofReal hc φ ψ] at hae

/-- Bidirectional complementary slackness for an integrable nonnegative cost `c`: given a dual
feasible pair `(φ, ψ)` and coupling `π`, almost-everywhere membership in `TauCeti.contactSet` is
equivalent to equality between the dual value and `(∫⁻ z, ENNReal.ofReal (c z) ∂π).toReal`. -/
theorem ae_mem_contactSet_iff_kantorovichDualValue_eq {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {c : X × Y → ℝ} (hc : ∀ z, 0 ≤ c z) {μ : Measure X} {ν : Measure Y}
    {π : Measure (X × Y)} {φ : X → ℝ} {ψ : Y → ℝ} (hc_int : Integrable c π)
    (hfeas : TauCeti.DualFeasible (fun z ↦ (ENNReal.ofReal (c z) : EReal)) φ ψ)
    (hφ : Integrable φ μ) (hψ : Integrable ψ ν) (hπ : TauCeti.IsCoupling π μ ν) :
    (∀ᵐ z ∂π, z ∈ TauCeti.contactSet c (fun x ↦ (φ x : EReal)) (fun y ↦ (ψ y : EReal))) ↔
      TauCeti.kantorovichDualValue μ ν φ ψ = (∫⁻ z, ENNReal.ofReal (c z) ∂π).toReal := by
  refine ⟨fun hae ↦ ?_, ae_mem_contactSet_of_dualFeasible_eq hc hc_int hfeas hφ hψ hπ⟩
  have hcert := isDualCertificate_of_dualFeasible_ae_contact hc hfeas hφ hψ hπ hae
  rw [hcert.lintegral_eq_ofReal, ENNReal.toReal_ofReal hcert.kantorovichDualValue_nonneg]

/-- Exact bidirectional bridge between `MeasureTheory.IsOneWassersteinKantorovichPotential` and
almost-everywhere membership in `TauCeti.contactSet` for an optimal `W₁` coupling `π`. -/
theorem isOneWassersteinKantorovichPotential_iff_ae_mem_contactSet {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : TauCeti.HasFiniteMoment 1 μ)
    (hν : TauCeti.HasFiniteMoment 1 ν) {π : Measure (X × X)}
    (hπ : TauCeti.IsOptimalCoupling (fun z : X × X ↦ edist z.1 z.2) π μ ν) {f : X → ℝ} :
    MeasureTheory.IsOneWassersteinKantorovichPotential μ ν f ↔
      LipschitzWith 1 f ∧
        ∀ᵐ z ∂π, z ∈ TauCeti.contactSet (fun w : X × X ↦ dist w.1 w.2)
          (fun x ↦ (f x : EReal)) (fun y ↦ (-f y : EReal)) := by
  rw [MeasureTheory.isOneWassersteinKantorovichPotential_iff_ae_eq_dist hμ hν hπ]
  refine and_congr_right fun _ ↦ ?_
  have hneg : (fun y ↦ (-f y : EReal)) = fun y ↦ ((-f y : ℝ) : EReal) :=
    funext fun y ↦ (EReal.coe_neg (f y)).symm
  rw [hneg]
  refine Filter.eventually_congr (.of_forall fun z ↦ ?_)
  have hmem : z ∈ TauCeti.contactSet (fun w : X × X ↦ dist w.1 w.2)
      (fun x ↦ (f x : EReal)) (fun y ↦ ((-f y : ℝ) : EReal)) ↔
      f z.1 + (-f z.2) = dist z.1 z.2 := by
    simpa only [Prod.mk.eta] using
      TauCeti.mk_mem_contactSet_coe_iff (fun w : X × X ↦ dist w.1 w.2) f (fun y ↦ -f y) z.1 z.2
  rw [hmem, ← sub_eq_add_neg]

/-- Dual-feasibility formulation of `isOneWassersteinKantorovichPotential_iff_ae_mem_contactSet`. -/
theorem isOneWassersteinKantorovichPotential_iff_dualFeasible_ae_mem_contactSet {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : TauCeti.HasFiniteMoment 1 μ)
    (hν : TauCeti.HasFiniteMoment 1 ν) {π : Measure (X × X)}
    (hπ : TauCeti.IsOptimalCoupling (fun z : X × X ↦ edist z.1 z.2) π μ ν) {f : X → ℝ} :
    MeasureTheory.IsOneWassersteinKantorovichPotential μ ν f ↔
      TauCeti.DualFeasible (fun z : X × X ↦ (edist z.1 z.2 : EReal)) f (-f) ∧
        ∀ᵐ z ∂π, z ∈ TauCeti.contactSet (fun w : X × X ↦ dist w.1 w.2)
          (fun x ↦ (f x : EReal)) (fun y ↦ (-f y : EReal)) := by
  rw [isOneWassersteinKantorovichPotential_iff_ae_mem_contactSet hμ hν hπ,
    dualFeasible_edist_neg_iff_lipschitzWith_one]

/-- Superdifferential formulation of `1`-Wasserstein complementary slackness: `f` is a
`1`-Wasserstein Kantorovich potential if and only if `f` is `1`-Lipschitz and any optimal `W₁`
coupling concentrates on `TauCeti.cSuperdifferential dist f`. -/
theorem isOneWassersteinKantorovichPotential_iff_ae_mem_cSuperdifferential {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : TauCeti.HasFiniteMoment 1 μ)
    (hν : TauCeti.HasFiniteMoment 1 ν) {π : Measure (X × X)}
    (hπ : TauCeti.IsOptimalCoupling (fun z : X × X ↦ edist z.1 z.2) π μ ν) {f : X → ℝ} :
    MeasureTheory.IsOneWassersteinKantorovichPotential μ ν f ↔
      LipschitzWith 1 f ∧
        ∀ᵐ z ∂π, z ∈ TauCeti.cSuperdifferential (fun w : X × X ↦ dist w.1 w.2)
          (fun x ↦ (f x : EReal)) := by
  rw [isOneWassersteinKantorovichPotential_iff_ae_mem_contactSet hμ hν hπ]
  refine and_congr_right fun hf ↦ ?_
  rw [cSuperdifferential_dist_eq_contactSet_neg hf]

end WeakDualityAndComplementarySlackness

/-! ### 3. Lipschitz pushforward and Kantorovich–Rubinstein pullback -/

section LipschitzPushforwardAndPullback

/-- Pushforward of probability measures by a `K`-Lipschitz measurable map scales `p`-Wasserstein
extended distance by at most `K`. -/
theorem pushforward_lipschitz_wasserstein_le {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {p : ℝ≥0∞} {K : ℝ≥0}
    {f : X → Y} (hdY : Measurable fun z : Y × Y ↦ edist z.1 z.2) (hf : Measurable f)
    (hLip : LipschitzWith K f) (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    TauCeti.wassersteinEDist p (μ.map f) (ν.map f) ≤ K * TauCeti.wassersteinEDist p μ ν :=
  TauCeti.wassersteinEDist_map_le_mul hdY hf hLip μ ν

/-- Projected Wasserstein reformulation of `pushforward_lipschitz_wasserstein_le`. -/
theorem projectedWassersteinEDist_le_mul_wassersteinEDist {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {p : ℝ≥0∞} {K : ℝ≥0}
    {f : X → Y} (hdY : Measurable fun z : Y × Y ↦ edist z.1 z.2) (hf : Measurable f)
    (hLip : LipschitzWith K f) (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    MeasureTheory.projectedWassersteinEDist p f μ ν ≤ K * TauCeti.wassersteinEDist p μ ν := by
  rw [MeasureTheory.projectedWassersteinEDist_def]
  exact pushforward_lipschitz_wasserstein_le hdY hf hLip μ ν

/-- Contraction bound for `1`-Lipschitz projections: projecting two probability measures along a
measurable `1`-Lipschitz map cannot increase their `p`-Wasserstein extended distance. -/
theorem projectedWassersteinEDist_le_wassersteinEDist_of_lipschitzOne {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {p : ℝ≥0∞} {f : X → Y} (hdY : Measurable fun z : Y × Y ↦ edist z.1 z.2) (hf : Measurable f)
    (hLip : LipschitzWith 1 f) (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    MeasureTheory.projectedWassersteinEDist p f μ ν ≤ TauCeti.wassersteinEDist p μ ν := by
  simpa only [ENNReal.coe_one, one_mul] using
    projectedWassersteinEDist_le_mul_wassersteinEDist (p := p) hdY hf hLip μ ν

/-- Projected Wasserstein bound for a continuous linear map `L : E →L[ℝ] F` between real
seminormed spaces: `projectedWassersteinEDist p L μ ν ≤ ‖L‖₊ * wassersteinEDist p μ ν`. -/
theorem projectedWassersteinEDist_continuousLinearMap_le {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (hdF : Measurable fun z : F × F ↦ edist z.1 z.2) (p : ℝ≥0∞) (L : E →L[ℝ] F)
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasureTheory.projectedWassersteinEDist p L μ ν ≤
      ‖L‖₊ * TauCeti.wassersteinEDist p μ ν :=
  projectedWassersteinEDist_le_mul_wassersteinEDist hdF L.continuous.measurable L.lipschitzWith μ ν

/-- Contraction bound for a continuous linear map `L : E →L[ℝ] F` of operator norm at most `1`. -/
theorem projectedWassersteinEDist_continuousLinearMap_le_of_norm_le_one {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (hdF : Measurable fun z : F × F ↦ edist z.1 z.2) (p : ℝ≥0∞) {L : E →L[ℝ] F}
    (hL : ‖L‖ ≤ 1) (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasureTheory.projectedWassersteinEDist p L μ ν ≤ TauCeti.wassersteinEDist p μ ν := by
  refine (projectedWassersteinEDist_continuousLinearMap_le hdF p L μ ν).trans ?_
  have hnorm : (‖L‖₊ : ℝ≥0∞) ≤ 1 := by exact_mod_cast hL
  exact (mul_le_mul' hnorm le_rfl).trans (one_mul _).le

/-- General change-of-variables pullback identity for `TauCeti.kantorovichDualValue` under
pushforward measures `(μ.map f, ν.map g)`. -/
theorem kantorovichDualValue_map_eq_comp_pair {X Y X' Y' : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace X'] [MeasurableSpace Y'] {μ : Measure X} {ν : Measure Y}
    {f : X → X'} {g : Y → Y'} {φ : X' → ℝ} {ψ : Y' → ℝ}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g ν)
    (hφ : AEStronglyMeasurable φ (μ.map f)) (hψ : AEStronglyMeasurable ψ (ν.map g)) :
    TauCeti.kantorovichDualValue (μ.map f) (ν.map g) φ ψ =
      TauCeti.kantorovichDualValue μ ν (φ ∘ f) (ψ ∘ g) := by
  rw [TauCeti.kantorovichDualValue_def, TauCeti.kantorovichDualValue_def,
    integral_map hf hφ, integral_map hg hψ]
  rfl

/-- Pullback identity for the Kantorovich–Rubinstein dual value at `(g, -g)` along a measurable
map `f : X → Y`. -/
theorem kantorovichDualValue_map_eq_comp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ ν : Measure X} {f : X → Y} {g : Y → ℝ}
    (hfμ : AEMeasurable f μ) (hfν : AEMeasurable f ν)
    (hgμ : AEStronglyMeasurable g (μ.map f)) (hgν : AEStronglyMeasurable g (ν.map f)) :
    TauCeti.kantorovichDualValue (μ.map f) (ν.map f) g (-g) =
      TauCeti.kantorovichDualValue μ ν (g ∘ f) (-(g ∘ f)) := by
  simpa only [Pi.neg_comp] using
    kantorovichDualValue_map_eq_comp_pair hfμ hfν hgμ hgν.neg

/-- Kantorovich–Rubinstein pullback weak duality: for a `1`-Lipschitz function `g : Y → ℝ` and a
map `f : X → Y`, the pulled-back dual value at `(g ∘ f, -(g ∘ f))` is bounded by
`MeasureTheory.projectedWassersteinEDist 1 f μ ν`. -/
theorem ofReal_kantorovichDualValue_comp_le_projectedWassersteinEDist {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [PseudoEMetricSpace Y] [OpensMeasurableSpace Y]
    {μ ν : Measure X} {f : X → Y} {g : Y → ℝ}
    (hfμ : AEMeasurable f μ) (hfν : AEMeasurable f ν)
    (hg : LipschitzWith 1 g) (hμ : Integrable (g ∘ f) μ) (hν : Integrable (g ∘ f) ν) :
    ENNReal.ofReal (TauCeti.kantorovichDualValue μ ν (g ∘ f) (-(g ∘ f))) ≤
      MeasureTheory.projectedWassersteinEDist 1 f μ ν := by
  have hg_meas : AEStronglyMeasurable g (μ.map f) := hg.continuous.aestronglyMeasurable
  have hg_meas' : AEStronglyMeasurable g (ν.map f) := hg.continuous.aestronglyMeasurable
  have hμ' : Integrable g (μ.map f) := (integrable_map_measure hg_meas hfμ).2 hμ
  have hν' : Integrable g (ν.map f) := (integrable_map_measure hg_meas' hfν).2 hν
  rw [← kantorovichDualValue_map_eq_comp hfμ hfν hg_meas hg_meas',
    MeasureTheory.projectedWassersteinEDist_def]
  exact ofReal_kantorovichDualValue_neg_le_wassersteinEDist_one hg hμ' hν'

/-- Combined Kantorovich–Rubinstein pullback and Lipschitz pushforward chain:
`ENNReal.ofReal (kantorovichDualValue μ ν (g ∘ f) (-(g ∘ f)))` is bounded by
`projectedWassersteinEDist 1 f μ ν`, which is bounded by `K * wassersteinEDist 1 μ ν`. -/
theorem ofReal_kantorovichDualValue_comp_le_mul_wassersteinEDist {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    [OpensMeasurableSpace Y] {K : ℝ≥0} {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f : X → Y} {g : Y → ℝ}
    (hdY : Measurable fun z : Y × Y ↦ edist z.1 z.2) (hf : Measurable f)
    (hLip : LipschitzWith K f) (hg : LipschitzWith 1 g)
    (hμ : Integrable (g ∘ f) μ) (hν : Integrable (g ∘ f) ν) :
    ENNReal.ofReal (TauCeti.kantorovichDualValue μ ν (g ∘ f) (-(g ∘ f))) ≤
        MeasureTheory.projectedWassersteinEDist 1 f μ ν ∧
      MeasureTheory.projectedWassersteinEDist 1 f μ ν ≤ K * TauCeti.wassersteinEDist 1 μ ν :=
  ⟨ofReal_kantorovichDualValue_comp_le_projectedWassersteinEDist
      hf.aemeasurable hf.aemeasurable hg hμ hν,
    projectedWassersteinEDist_le_mul_wassersteinEDist hdY hf hLip μ ν⟩

end LipschitzPushforwardAndPullback

/-! ### 4. Sliced Wasserstein comparison bounds and Hilbert projections -/

section SlicedWassersteinBounds

/-- Uniform `K`-Lipschitz slice comparison bound: if `σ` is a probability slicing measure and
`Φ θ : X → Z` is measurable and `K`-Lipschitz for `σ`-a.e. `θ`, then
`slicedWassersteinEDist p Φ σ μ ν ≤ K * wassersteinEDist p μ ν`. -/
theorem slicedWassersteinEDist_le_mul_wassersteinEDist {Θ X Z : Type*} [MeasurableSpace Θ]
    [MeasurableSpace X] [MeasurableSpace Z] [PseudoEMetricSpace X] [PseudoEMetricSpace Z]
    (hdZ : Measurable fun z : Z × Z ↦ edist z.1 z.2) (p : ℝ≥0∞) {K : ℝ≥0}
    {Φ : Θ → X → Z} {σ : Measure Θ} [IsProbabilityMeasure σ]
    (hΦ_meas : ∀ᵐ θ ∂σ, Measurable (Φ θ)) (hΦ_lip : ∀ᵐ θ ∂σ, LipschitzWith K (Φ θ))
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : AEStronglyMeasurable (fun θ ↦ MeasureTheory.projectedWassersteinEDist p (Φ θ) μ ν) σ) :
    MeasureTheory.slicedWassersteinEDist p Φ σ μ ν ≤ K * TauCeti.wassersteinEDist p μ ν := by
  by_cases hp : p = 0
  · subst hp
    rw [MeasureTheory.slicedWassersteinEDist_exponent_zero hm]
    exact zero_le
  · rw [MeasureTheory.slicedWassersteinEDist_def]
    have hconst : eLpNorm (fun _ : Θ ↦ (K : ℝ≥0∞) * TauCeti.wassersteinEDist p μ ν) p σ =
        (K : ℝ≥0∞) * TauCeti.wassersteinEDist p μ ν := by
      rw [eLpNorm_const _ hp (IsProbabilityMeasure.ne_zero σ), measure_univ, ENNReal.one_rpow,
        eNorm_eq_self, mul_one]
    rw [← hconst]
    refine eLpNorm_mono_eNorm_ae hm ?_
    filter_upwards [hΦ_meas, hΦ_lip] with θ hθm hθl
    simp only [eNorm_eq_self]
    exact projectedWassersteinEDist_le_mul_wassersteinEDist hdZ hθm hθl μ ν

/-- Main sliced-to-ambient Wasserstein comparison bridge: for any `σ`-a.e. measurable,
`1`-Lipschitz slicing family `Φ : Θ → X → Z` with `σ`-a.e. strongly measurable directional profile
and probability measures `σ, μ, ν`,
`MeasureTheory.slicedWassersteinEDist p Φ σ μ ν ≤ TauCeti.wassersteinEDist p μ ν`. -/
theorem slicedWasserstein_le_wasserstein_bridge {Θ X Z : Type*} [MeasurableSpace Θ]
    [MeasurableSpace X] [MeasurableSpace Z] [PseudoEMetricSpace X] [PseudoEMetricSpace Z]
    (hdZ : Measurable fun z : Z × Z ↦ edist z.1 z.2) (p : ℝ≥0∞)
    {Φ : Θ → X → Z} {σ : Measure Θ} [IsProbabilityMeasure σ]
    (hΦ_meas : ∀ᵐ θ ∂σ, Measurable (Φ θ)) (hΦ_lip : ∀ᵐ θ ∂σ, LipschitzWith 1 (Φ θ))
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : AEStronglyMeasurable (fun θ ↦ MeasureTheory.projectedWassersteinEDist p (Φ θ) μ ν) σ) :
    MeasureTheory.slicedWassersteinEDist p Φ σ μ ν ≤ TauCeti.wassersteinEDist p μ ν := by
  simpa only [ENNReal.coe_one, one_mul] using
    slicedWassersteinEDist_le_mul_wassersteinEDist hdZ p hΦ_meas hΦ_lip hm

/-- Jointly measurable Polish-target specialization of `slicedWasserstein_le_wasserstein_bridge`,
automatically discharging strong measurability of the directional Wasserstein profile. -/
theorem slicedWasserstein_le_wasserstein_of_measurable_uncurry {Θ X Z : Type*} [MeasurableSpace Θ]
    [MeasurableSpace X] [MeasurableSpace Z] [PseudoEMetricSpace X] [PseudoEMetricSpace Z]
    [PolishSpace Z] [BorelSpace Z] (p : ℝ≥0∞) {Φ : Θ → X → Z}
    (hΦ : Measurable (Function.uncurry Φ)) (σ : Measure Θ) [IsProbabilityMeasure σ]
    (hΦ_lip : ∀ᵐ θ ∂σ, LipschitzWith 1 (Φ θ)) (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    MeasureTheory.slicedWassersteinEDist p Φ σ μ ν ≤ TauCeti.wassersteinEDist p μ ν := by
  refine slicedWasserstein_le_wasserstein_bridge measurable_edist p ?_ hΦ_lip
    (MeasureTheory.measurable_projectedWassersteinEDist hΦ p μ ν).aestronglyMeasurable
  exact .of_forall fun θ ↦ hΦ.comp (measurable_const.prodMk measurable_id)

/-- Orthogonal projection onto a closed subspace `K` of a real inner product space (with
`K.HasOrthogonalProjection`) contracts `p`-Wasserstein extended distance whenever the ambient
`edist` is jointly measurable. -/
theorem projectedWassersteinEDist_orthogonalProjection_le_of_measurable_edist {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    (hdH : Measurable fun z : H × H ↦ edist z.1 z.2) (p : ℝ≥0∞) (K : Submodule ℝ H)
    [K.HasOrthogonalProjection] (μ ν : Measure H) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    MeasureTheory.projectedWassersteinEDist p K.orthogonalProjectionOnto μ ν ≤
      TauCeti.wassersteinEDist p μ ν := by
  have hdK : Measurable fun z : K × K ↦ edist z.1 z.2 :=
    hdH.comp (measurable_subtype_coe.prodMap measurable_subtype_coe)
  have hmeas : Measurable (K.orthogonalProjectionOnto : H → K) :=
    (K.subtypeL.comp K.orthogonalProjectionOnto).continuous.measurable.subtype_mk
  exact projectedWassersteinEDist_le_wassersteinEDist_of_lipschitzOne hdK hmeas
    K.lipschitzWith_orthogonalProjectionOnto μ ν

/-- Orthogonal projection onto a subspace `K` (`[K.HasOrthogonalProjection]`) of a
second-countable real inner product space contracts `p`-Wasserstein extended distance. -/
theorem projectedWassersteinEDist_orthogonalProjection_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] (p : ℝ≥0∞) (K : Submodule ℝ H) [K.HasOrthogonalProjection]
    (μ ν : Measure H) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasureTheory.projectedWassersteinEDist p K.orthogonalProjectionOnto μ ν ≤
      TauCeti.wassersteinEDist p μ ν :=
  projectedWassersteinEDist_orthogonalProjection_le_of_measurable_edist measurable_edist p K μ ν

/-- Ambient-valued orthogonal projection `K.starProjection : H →L[ℝ] H` contracts
`p`-Wasserstein extended distance. -/
theorem projectedWassersteinEDist_starProjection_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    (hdH : Measurable fun z : H × H ↦ edist z.1 z.2) (p : ℝ≥0∞) (K : Submodule ℝ H)
    [K.HasOrthogonalProjection] (μ ν : Measure H) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    MeasureTheory.projectedWassersteinEDist p K.starProjection μ ν ≤
      TauCeti.wassersteinEDist p μ ν :=
  projectedWassersteinEDist_continuousLinearMap_le_of_norm_le_one hdH p K.starProjection_norm_le
    μ ν

/-- Inner-product Hilbert slice hierarchy: for unit-ball directions `u : Θ → H` (`‖u θ‖ ≤ 1`
`σ`-a.e.), the inner-product sliced Wasserstein distance is bounded by the max-sliced Wasserstein
distance, which in turn is bounded by the ambient Wasserstein distance. -/
theorem slicedWassersteinEDist_inner_le_maxSliced_le_wasserstein {Θ H : Type*} [MeasurableSpace Θ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [OpensMeasurableSpace H]
    (p : ℝ≥0∞) {u : Θ → H} {σ : Measure Θ} [IsProbabilityMeasure σ]
    (hu : ∀ᵐ θ ∂σ, ‖u θ‖ ≤ 1) (μ ν : Measure H) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]
    (hm : AEStronglyMeasurable
      (fun θ ↦ MeasureTheory.projectedWassersteinEDist p (fun x ↦ ⟪u θ, x⟫) μ ν) σ) :
    MeasureTheory.slicedWassersteinEDist p (fun θ x ↦ ⟪u θ, x⟫) σ μ ν ≤
        MeasureTheory.maxSlicedWassersteinEDist p μ ν ∧
      MeasureTheory.maxSlicedWassersteinEDist p μ ν ≤ TauCeti.wassersteinEDist p μ ν := by
  let L : Θ → StrongDual ℝ H := fun θ ↦ innerSL ℝ (u θ)
  have hLeq : (fun θ x ↦ L θ x) = fun θ x ↦ ⟪u θ, x⟫ := by
    funext θ x
    exact innerSL_apply_apply (𝕜 := ℝ) (u θ) x
  have hL : ∀ᵐ θ ∂σ, ‖L θ‖ ≤ 1 := by
    filter_upwards [hu] with θ hθ
    simpa only [L, innerSL_apply_norm] using hθ
  have hmL : AEStronglyMeasurable
      (fun θ ↦ MeasureTheory.projectedWassersteinEDist p (fun x ↦ L θ x) μ ν) σ := by
    simpa only [L, innerSL_apply_apply] using hm
  refine ⟨?_,
    MeasureTheory.maxSlicedWassersteinEDist_le_wassersteinEDist_of_isProbabilityMeasure p μ ν⟩
  rw [← hLeq]
  exact MeasureTheory.slicedWassersteinEDist_le_maxSlicedWassersteinEDist_of_aestronglyMeasurable
    p hL hmL

/-- Transitive inner-product sliced-to-ambient Wasserstein comparison bound. -/
theorem slicedWassersteinEDist_inner_le_wasserstein {Θ H : Type*} [MeasurableSpace Θ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [OpensMeasurableSpace H]
    (p : ℝ≥0∞) {u : Θ → H} {σ : Measure Θ} [IsProbabilityMeasure σ]
    (hu : ∀ᵐ θ ∂σ, ‖u θ‖ ≤ 1) (μ ν : Measure H) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]
    (hm : AEStronglyMeasurable
      (fun θ ↦ MeasureTheory.projectedWassersteinEDist p (fun x ↦ ⟪u θ, x⟫) μ ν) σ) :
    MeasureTheory.slicedWassersteinEDist p (fun θ x ↦ ⟪u θ, x⟫) σ μ ν ≤
      TauCeti.wassersteinEDist p μ ν :=
  let ⟨h1, h2⟩ := slicedWassersteinEDist_inner_le_maxSliced_le_wasserstein p hu μ ν hm
  h1.trans h2

/-- Jointly measurable specialization of `slicedWassersteinEDist_inner_le_maxSliced_le_wasserstein`
using Polish-target measurability of `projectedWassersteinEDist` on `ℝ`. -/
theorem slicedWassersteinEDist_inner_le_maxSliced_le_wasserstein_of_measurable {Θ H : Type*}
    [MeasurableSpace Θ] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]
    [OpensMeasurableSpace H] (p : ℝ≥0∞) {u : Θ → H}
    (hu_meas : Measurable (Function.uncurry fun θ x ↦ ⟪u θ, x⟫))
    (σ : Measure Θ) [IsProbabilityMeasure σ] (hu : ∀ᵐ θ ∂σ, ‖u θ‖ ≤ 1)
    (μ ν : Measure H) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasureTheory.slicedWassersteinEDist p (fun θ x ↦ ⟪u θ, x⟫) σ μ ν ≤
        MeasureTheory.maxSlicedWassersteinEDist p μ ν ∧
      MeasureTheory.maxSlicedWassersteinEDist p μ ν ≤ TauCeti.wassersteinEDist p μ ν :=
  slicedWassersteinEDist_inner_le_maxSliced_le_wasserstein p hu μ ν
    (MeasureTheory.measurable_projectedWassersteinEDist hu_meas p μ ν).aestronglyMeasurable

/-- Slicing along a family of contractive continuous linear operators `P : Θ → (H →L[ℝ] H)`
(in particular orthogonal projections, satisfying `‖P θ‖ ≤ 1` `σ`-a.e.) is bounded above by the
ambient `p`-Wasserstein distance whenever `edist` on `H × H` is measurable. -/
theorem slicedWassersteinEDist_orthogonalProjection_le_of_measurable_edist {Θ H : Type*}
    [MeasurableSpace Θ] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]
    [BorelSpace H] (hdH : Measurable fun z : H × H ↦ edist z.1 z.2) (p : ℝ≥0∞)
    {P : Θ → (H →L[ℝ] H)} {σ : Measure Θ} [IsProbabilityMeasure σ]
    (hP : ∀ᵐ θ ∂σ, ‖P θ‖ ≤ 1) (μ ν : Measure H) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]
    (hm : AEStronglyMeasurable
      (fun θ ↦ MeasureTheory.projectedWassersteinEDist p (fun x ↦ P θ x) μ ν) σ) :
    MeasureTheory.slicedWassersteinEDist p (fun θ x ↦ P θ x) σ μ ν ≤
      TauCeti.wassersteinEDist p μ ν := by
  refine slicedWasserstein_le_wasserstein_bridge hdH p
    (.of_forall fun θ ↦ (P θ).continuous.measurable) ?_ hm
  filter_upwards [hP] with θ hθ
  have hnorm : ‖P θ‖₊ ≤ 1 := by exact_mod_cast hθ
  exact (P θ).lipschitzWith.weaken hnorm

/-- Slicing along a family of contractive continuous linear operators `P : Θ → (H →L[ℝ] H)`
(such as orthogonal projections with `‖P θ‖ ≤ 1` `σ`-a.e.) on a second-countable real Hilbert
space is bounded above by `TauCeti.wassersteinEDist p μ ν`. -/
theorem slicedWassersteinEDist_orthogonalProjection_le {Θ H : Type*} [MeasurableSpace Θ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] (p : ℝ≥0∞) {P : Θ → (H →L[ℝ] H)} {σ : Measure Θ}
    [IsProbabilityMeasure σ] (hP : ∀ᵐ θ ∂σ, ‖P θ‖ ≤ 1) (μ ν : Measure H)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : AEStronglyMeasurable
      (fun θ ↦ MeasureTheory.projectedWassersteinEDist p (fun x ↦ P θ x) μ ν) σ) :
    MeasureTheory.slicedWassersteinEDist p (fun θ x ↦ P θ x) σ μ ν ≤
      TauCeti.wassersteinEDist p μ ν :=
  slicedWassersteinEDist_orthogonalProjection_le_of_measurable_edist measurable_edist p hP μ ν hm

/-- Jointly measurable Polish-Hilbert specialization of
`slicedWassersteinEDist_orthogonalProjection_le`. -/
theorem slicedWassersteinEDist_orthogonalProjection_le_of_measurable {Θ H : Type*}
    [MeasurableSpace Θ] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [PolishSpace H]
    [MeasurableSpace H] [BorelSpace H] (p : ℝ≥0∞) {P : Θ → (H →L[ℝ] H)}
    (hP_meas : Measurable (Function.uncurry fun θ x ↦ P θ x))
    (σ : Measure Θ) [IsProbabilityMeasure σ] (hP : ∀ᵐ θ ∂σ, ‖P θ‖ ≤ 1)
    (μ ν : Measure H) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasureTheory.slicedWassersteinEDist p (fun θ x ↦ P θ x) σ μ ν ≤
      TauCeti.wassersteinEDist p μ ν :=
  slicedWassersteinEDist_orthogonalProjection_le p hP μ ν
    (MeasureTheory.measurable_projectedWassersteinEDist hP_meas p μ ν).aestronglyMeasurable

end SlicedWassersteinBounds

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete non-vacuity and sharpness witness on `ℝ`: for `μ = δ₀`, `ν = δ₁`, and `f x = -x`,
the pair `(f, -f)` is dual feasible for `edist`, has exact `dist`-transform `-f`, attains
`kantorovichDualValue = 1 = (W₁(δ₀, δ₁)).toReal`, and certifies optimality of the Dirac coupling
`δ_{(0, 1)}` via almost-everywhere membership in `TauCeti.contactSet`. -/
theorem real_dirac_kantorovich_contact_witness :
    let μ : Measure ℝ := Measure.dirac 0
    let ν : Measure ℝ := Measure.dirac 1
    let π : Measure (ℝ × ℝ) := Measure.dirac (0, 1)
    let f : ℝ → ℝ := fun x ↦ -x
    TauCeti.DualFeasible (fun z : ℝ × ℝ ↦ (edist z.1 z.2 : EReal)) f (-f) ∧
      (∀ y : ℝ, TauCeti.cTransform (fun z : ℝ × ℝ ↦ dist z.1 z.2)
        (fun x ↦ (f x : EReal)) y = (-f y : EReal)) ∧
      TauCeti.kantorovichDualValue μ ν f (-f) = 1 ∧
      (TauCeti.wassersteinEDist 1 μ ν).toReal = 1 ∧
      (∀ᵐ z ∂π, z ∈ TauCeti.contactSet (fun w : ℝ × ℝ ↦ dist w.1 w.2)
        (fun x ↦ (f x : EReal)) (fun y ↦ (-f y : EReal))) ∧
      TauCeti.IsOptimalCoupling (fun z : ℝ × ℝ ↦ edist z.1 z.2) π μ ν := by
  intro μ ν π f
  have hf_lip : LipschitzWith 1 f := LipschitzWith.id.neg
  have hfeas : TauCeti.DualFeasible (fun z : ℝ × ℝ ↦ (edist z.1 z.2 : EReal)) f (-f) :=
    dualFeasible_edist_neg_iff_lipschitzWith_one.2 hf_lip
  have hct : ∀ y : ℝ, TauCeti.cTransform (fun z : ℝ × ℝ ↦ dist z.1 z.2)
      (fun x ↦ (f x : EReal)) y = (-f y : EReal) :=
    cTransform_dist_eq_neg_of_lipschitzWith_one hf_lip
  have hval : TauCeti.kantorovichDualValue μ ν f (-f) = 1 := by
    rw [kantorovichDualValue_neg_eq_sub]
    simp [μ, ν, f]
  have hW1 : (TauCeti.wassersteinEDist 1 μ ν).toReal = 1 := by
    rw [TauCeti.wassersteinEDist_dirac_dirac one_ne_zero]
    simp [edist_dist]
  have hπ_coup : TauCeti.IsCoupling π μ ν := by
    rw [isCoupling_iff_marginal_fst_snd]
    exact ⟨by simp [π, μ], by simp [π, ν]⟩
  have hneg : (fun y : ℝ ↦ (-f y : EReal)) = fun y : ℝ ↦ ((-f y : ℝ) : EReal) :=
    funext fun y ↦ (EReal.coe_neg (f y)).symm
  have hae : ∀ᵐ z ∂π, z ∈ TauCeti.contactSet (fun w : ℝ × ℝ ↦ dist w.1 w.2)
      (fun x ↦ (f x : EReal)) (fun y ↦ (-f y : EReal)) := by
    rw [hneg, ae_dirac_iff]
    · rw [TauCeti.mk_mem_contactSet_coe_iff]
      simp [f]
    · have hmeas : MeasurableSet (TauCeti.dualContactSet
          (fun w : ℝ × ℝ ↦ ENNReal.ofReal (dist w.1 w.2)) f (fun y ↦ -f y)) :=
        TauCeti.measurableSet_dualContactSet
          (ENNReal.measurable_ofReal.comp measurable_dist) hf_lip.continuous.measurable
          hf_lip.neg.continuous.measurable
      rwa [TauCeti.dualContactSet_ofReal (fun w ↦ dist_nonneg) f (fun y ↦ -f y)] at hmeas
  have hopt : TauCeti.IsOptimalCoupling (fun z : ℝ × ℝ ↦ edist z.1 z.2) π μ ν := by
    have hed : (fun z : ℝ × ℝ ↦ edist z.1 z.2) = fun z ↦ ENNReal.ofReal (dist z.1 z.2) := by
      funext z
      exact edist_dist z.1 z.2
    rw [hed]
    have hfeas' : TauCeti.DualFeasible
        (fun z : ℝ × ℝ ↦ (ENNReal.ofReal (dist z.1 z.2) : EReal)) f (fun y ↦ -f y) := by
      have hedE : (fun z : ℝ × ℝ ↦ (edist z.1 z.2 : EReal)) =
          fun z : ℝ × ℝ ↦ (ENNReal.ofReal (dist z.1 z.2) : EReal) := by
        funext z
        rw [edist_dist]
      rwa [hedE] at hfeas
    have hae' : ∀ᵐ z ∂π, z ∈ TauCeti.contactSet (fun w : ℝ × ℝ ↦ dist w.1 w.2)
        (fun x ↦ (f x : EReal)) (fun y ↦ ((-f y : ℝ) : EReal)) := by
      rwa [hneg] at hae
    exact (isOptimalCoupling_of_dualFeasible_ae_contact (fun w ↦ dist_nonneg)
      hfeas' (integrable_dirac (by simp)) (integrable_dirac (by simp)) hπ_coup hae').1
  exact ⟨hfeas, hct, hval, hW1, hae, hopt⟩

/-- Concrete strict-inequality witness on `EuclideanSpace ℝ (Fin 2)`: orthogonal projection onto
the first coordinate axis annihilates the separation between `δ_{(0, 0)}` and `δ_{(0, 1)}`, giving
`slicedWassersteinEDist 1 = 0 < 1 = wassersteinEDist 1`. -/
theorem planar_orthogonalProjection_sliced_lt_wasserstein_witness :
    let K : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
      Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)}
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac 0
    let ν : Measure (EuclideanSpace ℝ (Fin 2)) :=
      Measure.dirac (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    let Φ : Unit → EuclideanSpace ℝ (Fin 2) → K := fun _ ↦ K.orthogonalProjectionOnto
    let σ : Measure Unit := Measure.dirac ()
    MeasureTheory.slicedWassersteinEDist 1 Φ σ μ ν = 0 ∧
      TauCeti.wassersteinEDist 1 μ ν = 1 ∧
      MeasureTheory.slicedWassersteinEDist 1 Φ σ μ ν < TauCeti.wassersteinEDist 1 μ ν := by
  intro K μ ν Φ σ
  have hortho : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    rw [Submodule.mem_span_singleton] at hv
    obtain ⟨a, rfl⟩ := hv
    rw [inner_smul_left, EuclideanSpace.inner_single_left]
    simp
  have hproj0 : K.orthogonalProjectionOnto 0 = 0 := map_zero _
  have hproj1 : K.orthogonalProjectionOnto (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 0 :=
    K.orthogonalProjectionOnto_apply_of_mem_orthogonal hortho
  have hmΦ : Measurable (Φ ()) :=
    (K.subtypeL.comp K.orthogonalProjectionOnto).continuous.measurable.subtype_mk
  have hsw : MeasureTheory.slicedWassersteinEDist 1 Φ σ μ ν = 0 := by
    have hproj : MeasureTheory.projectedWassersteinEDist 1 (Φ ()) μ ν = 0 := by
      rw [MeasureTheory.projectedWassersteinEDist_def, Measure.map_dirac' hmΦ 0,
        Measure.map_dirac' hmΦ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))]
      dsimp only [Φ]
      rw [hproj0, hproj1, TauCeti.wassersteinEDist_self]
    have hfun : (fun θ : Unit ↦ MeasureTheory.projectedWassersteinEDist 1 (Φ θ) μ ν) = 0 :=
      funext fun ⟨⟩ ↦ hproj
    rw [MeasureTheory.slicedWassersteinEDist_def, hfun, eLpNorm_zero]
  have hw : TauCeti.wassersteinEDist 1 μ ν = 1 := by
    rw [TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_dist, dist_zero_left,
      PiLp.norm_single]
    simp
  exact ⟨hsw, hw, by rw [hsw, hw]; exact zero_lt_one⟩

end Witnesses

end MeasureTheory.OptimalTransport.CouplingInterop
