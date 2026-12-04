module

public import PaperLib.Probability.BrownianMotion.RayKnight.LocalTime

import PaperLib.Probability.BrownianMotion.RayKnight.LaplaceFunctional
import PaperLib.Probability.BrownianMotion.RayKnight.TrotterLocalTime
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
# Trotter's Local Time Theorem and the Continuous-Time First Ray–Knight Theorem

This module formalizes Trotter's existence theorem for jointly continuous Brownian local time and
the continuous-time First Ray–Knight Theorem (Ray 1963; Knight 1963; Revuz–Yor Ch. XI §2 Thm. 2.2;
Mörters–Peres Thm. 6.40) on canonical probability and continuous-path carriers, together
with ergonomic choice-free interfaces, Meyer–Tanaka `(1 / 2)`-normalized corollaries, finite-grid
and single-point marginal identities, and concrete realizations on the canonical Wiener gluing
space `(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)`.

## Normalization conventions

1. **Lebesgue occupation-density local time (`first_ray_knight`, `brownianLocalTime`)**:
   under `IsBrownianLocalTime P X L`, the occupation-times identity holds directly against Lebesgue
   time `dt` (`∫_0^t g(s, X_s) ds = ∫_ℝ ∫_0^t g(s, x) dL_s(x) dx`), matching Trotter (1958) and
   Mörters–Peres (2010) Thms. 6.19 & 6.40. Under this normalization, for standard 1D Brownian
   motion `a + B_t` started at `a > 0` stopped at `T = inf {t ≥ 0 : a + B_t = 0}` and independent
   1D Brownian motions `W₁, W₂`,
   `{L_T(x) : x ∈ [0, a]} =_d {W₁(x)^2 + W₂(x)^2 : x ∈ [0, a]}` in `C(Icc 0 a, ℝ)`, with pointwise
   mean `2 x` and fourth-order radial moment `8 x^2`.
2. **Meyer–Tanaka `(1 / 2)` local time (`first_ray_knight_meyerTanaka`)**:
   scaling both continuous paths by `1 / 2` gives
   `{(1 / 2) L_T(x) : x ∈ [0, a]} =_d {(1 / 2) (W₁(x)^2 + W₂(x)^2) : x ∈ [0, a]}`, with pointwise
   `Exponential(1 / x)` marginals of mean `x`, matching the discrete-network / continuous-time unit
   jump-rate local-time convention in Zhai (2018) Corollary 2.3.

## Main declarations

* `ProbabilityTheory.trotter_exists_isBrownianLocalTime` (`theorem`): Trotter's existence of
  jointly continuous Brownian local time `IsBrownianLocalTime P B L` for every `IsBrownianReal B P`.
* `ProbabilityTheory.first_ray_knight` (`theorem`): continuous-time First Ray–Knight Theorem
  in `C(Icc 0 a, ℝ)` for `0 < a`, `IsBrownianReal B P`, `IsBrownianLocalTime P (a + B_t) L`, and
  independent `IsBrownianReal W₁ P'`, `IsBrownianReal W₂ P'`.
* `ProbabilityTheory.IsBrownianReal.isBrownianLocalTime_brownianLocalTime`,
  `ProbabilityTheory.IsBrownianReal.isBrownianLocalTime_displacedLocalTime`: Trotter local-time
  specifications for `brownianLocalTime` and `displacedBrownianLocalTime`
  (defined in `PaperLib.Probability.BrownianMotion.RayKnight.LocalTime`).
* `ProbabilityTheory.IsBrownianReal.first_ray_knight_displacedLocalTime`,
  `ProbabilityTheory.first_ray_knight_meyerTanaka`,
  `ProbabilityTheory.IsBrownianReal.first_ray_knight_displacedLocalTime_meyerTanaka`,
  `ProbabilityTheory.first_ray_knight_finset`,
  `ProbabilityTheory.first_ray_knight_meyerTanaka_finset`,
  `ProbabilityTheory.first_ray_knight_eval`,
  `ProbabilityTheory.first_ray_knight_gluedWiener`.
* `ProbabilityTheory.not_isBrownianLocalTime_const`: standard Lean axioms negative `[Nontrivial]`
  witness proving no spatially constant process can admit a jointly continuous `dt`-occupation
  local time.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Non-Degeneracy Witness for `IsBrownianLocalTime` -/

/-- **Negative witness for `IsBrownianLocalTime`**: no spatially constant process
`X t ω = c` on any probability space `(Ω, P)` can admit a local time `L` with respect to Lebesgue
time `dt`, because the occupation measure at time `t = 1` is concentrated on `{c}` whereas any
continuous spatial density vanishes against `{c}` under Lebesgue `volume`. -/
theorem not_isBrownianLocalTime_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (c : ℝ) (L : Ω → ℝ → StieltjesFunction ℝ≥0) :
    ¬ IsBrownianLocalTime P (fun _ _ ↦ c) L := by
  intro hL
  have := hL.prob
  have hae : ∀ᵐ ω ∂P, False := by
    filter_upwards [hasOccupationDensity_iff.mp hL.occ] with ω hocc
    let g : ℝ≥0 × ℝ → ℝ≥0∞ := fun p ↦ ({c} : Set ℝ).indicator 1 p.2
    have hg : Measurable g :=
      (measurable_const.indicator (measurableSet_singleton c)).comp measurable_snd
    have h1 := hocc g hg 1
    have hlhs : ∫⁻ s in Icc (0 : ℝ≥0) 1, g (s, c) ∂nnRealIdStieltjes.measure = 1 := by
      have hbot : IsBot (0 : ℝ≥0) := isBot_bot
      simp [g, lintegral_const, StieltjesFunction.measure_Icc, leftLim_eq_of_isBot hbot]
    have hrhs : ∫⁻ a : ℝ, (∫⁻ s in Icc (0 : ℝ≥0) 1, g (s, a) ∂(L ω a).measure) ∂volume = 0 := by
      have hae_ne : ∀ᵐ a : ℝ ∂volume, a ≠ c := by
        rw [ae_iff]
        simpa only [not_not, ofPred_eq_eq_singleton] using Real.volume_singleton (a := c)
      have hae_zero :
          (fun a : ℝ ↦ ∫⁻ s in Icc (0 : ℝ≥0) 1, g (s, a) ∂(L ω a).measure) =ᵐ[volume]
            fun _ ↦ 0 :=
        hae_ne.mono fun a ha ↦ by simp [g, ha]
      rw [lintegral_congr_ae hae_zero, lintegral_const, zero_mul]
    rw [hlhs, hrhs] at h1
    exact one_ne_zero h1
  exact absurd (ae_iff.mp hae) (by simp)

/-! ### 2. Trotter's Existence Theorem and Canonical Local-Time Interfaces -/

/-- **Trotter's Brownian Local Time Theorem** (Trotter 1958, *Illinois J. Math.* 2, 425–453;
Revuz–Yor 1999, Ch. VI, Thm. 1.7; Mörters–Peres 2010, Thm. 6.19): every one-dimensional standard
Brownian motion `IsBrownianReal B P` admits a jointly continuous occupation-density local time
`L : Ω → ℝ → StieltjesFunction ℝ≥0` satisfying `IsBrownianLocalTime P B L`. -/
theorem trotter_exists_isBrownianLocalTime.{u}
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) :
    ∃ L : Ω → ℝ → StieltjesFunction ℝ≥0, IsBrownianLocalTime P B L :=
  hB.exists_isBrownianLocalTime

/-- `brownianLocalTime P B` satisfies `IsBrownianLocalTime P B (brownianLocalTime P B)` for every
standard real Brownian motion `IsBrownianReal B P`. -/
theorem IsBrownianReal.isBrownianLocalTime_brownianLocalTime {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    IsBrownianLocalTime P B (brownianLocalTime P B) :=
  isBrownianLocalTime_brownianLocalTime_of_exists (trotter_exists_isBrownianLocalTime hB)

/-- `displacedBrownianLocalTime P B a` satisfies `IsBrownianLocalTime P (fun t ω ↦ a + B t ω)`. -/
theorem IsBrownianReal.isBrownianLocalTime_displacedLocalTime {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (a : ℝ) :
    IsBrownianLocalTime P (fun t ω ↦ a + B t ω) (displacedBrownianLocalTime P B a) :=
  isBrownianLocalTime_displacedBrownianLocalTime_of_exists
    (trotter_exists_isBrownianLocalTime hB) a

/-! ### 3. The Continuous-Time First Ray–Knight Theorem and Corollaries -/

/-- **The First Ray–Knight Theorem** (Ray 1963, *Illinois J. Math.* 7, 615–630; Knight 1963,
*Trans. Amer. Math. Soc.* 109, 56–86; Revuz–Yor 1999, Ch. XI, §2, Thm. 2.2; Mörters–Peres 2010,
Thm. 6.40): let `a > 0`, let `B` be a standard 1D Brownian motion under `P` so that `a + B_t` is a
1D Brownian motion started at `a` with `dt`-occupation local time `L` stopped at
`T = inf {t ≥ 0 : a + B_t = 0}`, and let `W₁, W₂` be independent standard 1D Brownian motions
under `P'`. Then the stopped local-time profile `(L_T(x))_{x ∈ [0, a]}` and the squared Euclidean
norm `(W₁(x)^2 + W₂(x)^2)_{x ∈ [0, a]}` have identical probability distribution on
`C(Icc (0 : ℝ) a, ℝ)`. -/
theorem first_ray_knight.{u, v}
    {Ω : Type u} {Ω' : Type v} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'}
    {a : ℝ} (ha : 0 < a)
    {B : ℝ≥0 → Ω → ℝ} {L : Ω → ℝ → StieltjesFunction ℝ≥0}
    {W₁ W₂ : ℝ≥0 → Ω' → ℝ}
    (hB : IsBrownianReal B P)
    (hL : IsBrownianLocalTime P (fun t ω ↦ a + B t ω) L)
    (hW₁ : IsBrownianReal W₁ P')
    (hW₂ : IsBrownianReal W₂ P')
    (hInd : IndepFun (fun ω t ↦ W₁ t ω) (fun ω t ↦ W₂ t ω) P') :
    P.map (stoppedLocalTimePath a ha.le B L) =
      P'.map (planarSquaredNormPath a W₁ W₂) :=
  first_ray_knight_of_pos ha hB hL hW₁ hW₂ hInd

/-- Choice-free First Ray–Knight Theorem phrased directly on `displacedBrownianLocalTime P B a`
with no auxiliary local-time binder `L`. -/
theorem IsBrownianReal.first_ray_knight_displacedLocalTime
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'}
    {a : ℝ} (ha : 0 < a)
    {B : ℝ≥0 → Ω → ℝ} {W₁ W₂ : ℝ≥0 → Ω' → ℝ}
    (hB : IsBrownianReal B P)
    (hW₁ : IsBrownianReal W₁ P')
    (hW₂ : IsBrownianReal W₂ P')
    (hInd : IndepFun (fun ω t ↦ W₁ t ω) (fun ω t ↦ W₂ t ω) P') :
    P.map (stoppedLocalTimePath a ha.le B (displacedBrownianLocalTime P B a)) =
      P'.map (planarSquaredNormPath a W₁ W₂) :=
  first_ray_knight ha hB (hB.isBrownianLocalTime_displacedLocalTime a) hW₁ hW₂ hInd

/-- **First Ray–Knight Theorem under Meyer–Tanaka `(1 / 2)` normalization**: scaling both
continuous paths on `C(Icc 0 a, ℝ)` by `1 / 2` yields equality in law between the Meyer–Tanaka
semimartingale local time `x ↦ (1 / 2) L_T(x)` and half the squared radial planar Brownian norm
`x ↦ (1 / 2) (W₁(x)^2 + W₂(x)^2)`. -/
theorem first_ray_knight_meyerTanaka
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'}
    {a : ℝ} (ha : 0 < a)
    {B : ℝ≥0 → Ω → ℝ} {L : Ω → ℝ → StieltjesFunction ℝ≥0}
    {W₁ W₂ : ℝ≥0 → Ω' → ℝ}
    (hB : IsBrownianReal B P)
    (hL : IsBrownianLocalTime P (fun t ω ↦ a + B t ω) L)
    (hW₁ : IsBrownianReal W₁ P')
    (hW₂ : IsBrownianReal W₂ P')
    (hInd : IndepFun (fun ω t ↦ W₁ t ω) (fun ω t ↦ W₂ t ω) P') :
    P.map (fun ω ↦ ((1 / 2 : ℝ) • stoppedLocalTimePath a ha.le B L ω)) =
      P'.map (fun ω' ↦ ((1 / 2 : ℝ) • planarSquaredNormPath a W₁ W₂ ω')) := by
  let scale : C(Icc (0 : ℝ) a, ℝ) → C(Icc (0 : ℝ) a, ℝ) := fun f ↦ (1 / 2 : ℝ) • f
  have hscale : Measurable scale := (continuous_const_smul (1 / 2 : ℝ)).measurable
  change P.map (scale ∘ stoppedLocalTimePath a ha.le B L) =
    P'.map (scale ∘ planarSquaredNormPath a W₁ W₂)
  rw [← AEMeasurable.map_map_of_aemeasurable hscale.aemeasurable
      (hL.aemeasurable_stoppedLocalTimePath ha.le hB),
    ← AEMeasurable.map_map_of_aemeasurable hscale.aemeasurable
      (aemeasurable_planarSquaredNormPath hW₁ hW₂),
    first_ray_knight ha hB hL hW₁ hW₂ hInd]

/-- Meyer–Tanaka `(1 / 2)`-normalized First Ray–Knight Theorem on
`displacedBrownianLocalTime P B a`. -/
theorem IsBrownianReal.first_ray_knight_displacedLocalTime_meyerTanaka
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'}
    {a : ℝ} (ha : 0 < a)
    {B : ℝ≥0 → Ω → ℝ} {W₁ W₂ : ℝ≥0 → Ω' → ℝ}
    (hB : IsBrownianReal B P)
    (hW₁ : IsBrownianReal W₁ P')
    (hW₂ : IsBrownianReal W₂ P')
    (hInd : IndepFun (fun ω t ↦ W₁ t ω) (fun ω t ↦ W₂ t ω) P') :
    P.map (fun ω ↦ ((1 / 2 : ℝ) •
        stoppedLocalTimePath a ha.le B (displacedBrownianLocalTime P B a) ω)) =
      P'.map (fun ω' ↦ ((1 / 2 : ℝ) • planarSquaredNormPath a W₁ W₂ ω')) :=
  first_ray_knight_meyerTanaka ha hB (hB.isBrownianLocalTime_displacedLocalTime a) hW₁ hW₂ hInd

/-- **Finite-dimensional marginal First Ray–Knight identity** (`dt`-occupation normalization) on any
finite spatial grid `I : Finset (Icc (0 : ℝ) a)`. -/
theorem first_ray_knight_finset
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'}
    {a : ℝ} (ha : 0 < a)
    {B : ℝ≥0 → Ω → ℝ} {L : Ω → ℝ → StieltjesFunction ℝ≥0}
    {W₁ W₂ : ℝ≥0 → Ω' → ℝ}
    (hB : IsBrownianReal B P)
    (hL : IsBrownianLocalTime P (fun t ω ↦ a + B t ω) L)
    (hW₁ : IsBrownianReal W₁ P')
    (hW₂ : IsBrownianReal W₂ P')
    (hInd : IndepFun (fun ω t ↦ W₁ t ω) (fun ω t ↦ W₂ t ω) P')
    (I : Finset (Icc (0 : ℝ) a)) :
    P.map (fun ω (x : I) ↦ L ω x.1.1 ((brownianZeroHittingTime a B ω).untopD 0)) =
      P'.map (fun ω' (x : I) ↦
        (W₁ x.1.1.toNNReal ω') ^ 2 + (W₂ x.1.1.toNNReal ω') ^ 2) := by
  let proj : C(Icc (0 : ℝ) a, ℝ) → (I → ℝ) := fun f x ↦ f x.1
  have hproj : Measurable proj := Measurable.of_eval fun x ↦ ContinuousMap.measurable_eval x.1
  have hae₁ : (fun ω (x : I) ↦ L ω x.1.1 ((brownianZeroHittingTime a B ω).untopD 0)) =ᵐ[P]
      proj ∘ stoppedLocalTimePath a ha.le B L := by
    filter_upwards [hL.stoppedLocalTimePath_apply_ae ha.le hB] with ω hω
    funext x
    exact (hω x.1).symm
  have hae₂ : (fun ω' (x : I) ↦ (W₁ x.1.1.toNNReal ω') ^ 2 + (W₂ x.1.1.toNNReal ω') ^ 2) =ᵐ[P']
      proj ∘ planarSquaredNormPath a W₁ W₂ := by
    filter_upwards [planarSquaredNormPath_apply_ae (a := a) hW₁ hW₂] with ω' hω'
    funext x
    exact (hω' x.1).symm
  rw [Measure.map_congr hae₁, Measure.map_congr hae₂,
    ← AEMeasurable.map_map_of_aemeasurable hproj.aemeasurable
      (hL.aemeasurable_stoppedLocalTimePath ha.le hB),
    ← AEMeasurable.map_map_of_aemeasurable hproj.aemeasurable
      (aemeasurable_planarSquaredNormPath hW₁ hW₂),
    first_ray_knight ha hB hL hW₁ hW₂ hInd]

/-- **Finite-dimensional marginal First Ray–Knight identity under Meyer–Tanaka `(1 / 2)`
normalization** on any finite spatial grid `I : Finset (Icc (0 : ℝ) a)`. -/
theorem first_ray_knight_meyerTanaka_finset
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'}
    {a : ℝ} (ha : 0 < a)
    {B : ℝ≥0 → Ω → ℝ} {L : Ω → ℝ → StieltjesFunction ℝ≥0}
    {W₁ W₂ : ℝ≥0 → Ω' → ℝ}
    (hB : IsBrownianReal B P)
    (hL : IsBrownianLocalTime P (fun t ω ↦ a + B t ω) L)
    (hW₁ : IsBrownianReal W₁ P')
    (hW₂ : IsBrownianReal W₂ P')
    (hInd : IndepFun (fun ω t ↦ W₁ t ω) (fun ω t ↦ W₂ t ω) P')
    (I : Finset (Icc (0 : ℝ) a)) :
    P.map (fun ω (x : I) ↦ (1 / 2 : ℝ) * L ω x.1.1 ((brownianZeroHittingTime a B ω).untopD 0)) =
      P'.map (fun ω' (x : I) ↦
        (1 / 2 : ℝ) * ((W₁ x.1.1.toNNReal ω') ^ 2 + (W₂ x.1.1.toNNReal ω') ^ 2)) := by
  let projScale : C(Icc (0 : ℝ) a, ℝ) → (I → ℝ) := fun f x ↦ (1 / 2 : ℝ) * f x.1
  have hprojScale : Measurable projScale :=
    Measurable.of_eval fun x ↦ measurable_const.mul (ContinuousMap.measurable_eval x.1)
  have hae₁ :
      (fun ω (x : I) ↦ (1 / 2 : ℝ) * L ω x.1.1 ((brownianZeroHittingTime a B ω).untopD 0)) =ᵐ[P]
        projScale ∘ stoppedLocalTimePath a ha.le B L := by
    filter_upwards [hL.stoppedLocalTimePath_apply_ae ha.le hB] with ω hω
    funext x
    simp [projScale, hω x.1]
  have hae₂ :
      (fun ω' (x : I) ↦
        (1 / 2 : ℝ) * ((W₁ x.1.1.toNNReal ω') ^ 2 + (W₂ x.1.1.toNNReal ω') ^ 2)) =ᵐ[P']
        projScale ∘ planarSquaredNormPath a W₁ W₂ := by
    filter_upwards [planarSquaredNormPath_apply_ae (a := a) hW₁ hW₂] with ω' hω'
    funext x
    simp [projScale, hω' x.1]
  rw [Measure.map_congr hae₁, Measure.map_congr hae₂,
    ← AEMeasurable.map_map_of_aemeasurable hprojScale.aemeasurable
      (hL.aemeasurable_stoppedLocalTimePath ha.le hB),
    ← AEMeasurable.map_map_of_aemeasurable hprojScale.aemeasurable
      (aemeasurable_planarSquaredNormPath hW₁ hW₂),
    first_ray_knight ha hB hL hW₁ hW₂ hInd]

/-- **Single-point marginal First Ray–Knight identity** at any spatial level `x ∈ Icc (0 : ℝ) a`. -/
theorem first_ray_knight_eval
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'}
    {a : ℝ} (ha : 0 < a)
    {B : ℝ≥0 → Ω → ℝ} {L : Ω → ℝ → StieltjesFunction ℝ≥0}
    {W₁ W₂ : ℝ≥0 → Ω' → ℝ}
    (hB : IsBrownianReal B P)
    (hL : IsBrownianLocalTime P (fun t ω ↦ a + B t ω) L)
    (hW₁ : IsBrownianReal W₁ P')
    (hW₂ : IsBrownianReal W₂ P')
    (hInd : IndepFun (fun ω t ↦ W₁ t ω) (fun ω t ↦ W₂ t ω) P')
    (x : Icc (0 : ℝ) a) :
    P.map (fun ω ↦ L ω x.1 ((brownianZeroHittingTime a B ω).untopD 0)) =
      P'.map (fun ω' ↦ (W₁ x.1.toNNReal ω') ^ 2 + (W₂ x.1.toNNReal ω') ^ 2) := by
  let evalx : C(Icc (0 : ℝ) a, ℝ) → ℝ := fun f ↦ f x
  have heval : Measurable evalx := ContinuousMap.measurable_eval x
  have hae₁ : (fun ω ↦ L ω x.1 ((brownianZeroHittingTime a B ω).untopD 0)) =ᵐ[P]
      evalx ∘ stoppedLocalTimePath a ha.le B L :=
    (hL.stoppedLocalTimePath_apply_ae ha.le hB).mono fun _ hω ↦ (hω x).symm
  have hae₂ : (fun ω' ↦ (W₁ x.1.toNNReal ω') ^ 2 + (W₂ x.1.toNNReal ω') ^ 2) =ᵐ[P']
      evalx ∘ planarSquaredNormPath a W₁ W₂ :=
    (planarSquaredNormPath_apply_ae (a := a) hW₁ hW₂).mono fun _ hω' ↦ (hω' x).symm
  rw [Measure.map_congr hae₁, Measure.map_congr hae₂,
    ← AEMeasurable.map_map_of_aemeasurable heval.aemeasurable
      (hL.aemeasurable_stoppedLocalTimePath ha.le hB),
    ← AEMeasurable.map_map_of_aemeasurable heval.aemeasurable
      (aemeasurable_planarSquaredNormPath hW₁ hW₂),
    first_ray_knight ha hB hL hW₁ hW₂ hInd]

/-- **Concrete realization of the First Ray–Knight Theorem** on the canonical Wiener
gluing space `(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)` and its independent product
`(stdWienerInfinitePi.prod stdWienerInfinitePi)` for every `a > 0`. -/
theorem first_ray_knight_gluedWiener {a : ℝ} (ha : 0 < a) :
    stdWienerInfinitePi.map
        (stoppedLocalTimePath a ha.le gluedWienerProcess
          (displacedBrownianLocalTime stdWienerInfinitePi gluedWienerProcess a)) =
      (stdWienerInfinitePi.prod stdWienerInfinitePi).map
        (planarSquaredNormPath a
          (fun t p ↦ gluedWienerProcess t p.1)
          (fun t p ↦ gluedWienerProcess t p.2)) := by
  let Ω₁ := ℕ → C(unitInterval, ℝ)
  have h1 : IsBrownianReal (fun t (p : Ω₁ × Ω₁) ↦ gluedWienerProcess t p.1)
      (stdWienerInfinitePi.prod stdWienerInfinitePi) :=
    ⟨⟨fun I ↦ (isBrownianReal_gluedWienerProcess.hasLaw I).comp
        MeasureTheory.measurePreserving_fst.hasLaw⟩,
      MeasureTheory.measurePreserving_fst.quasiMeasurePreserving.ae
        isBrownianReal_gluedWienerProcess.cont⟩
  have h2 : IsBrownianReal (fun t (p : Ω₁ × Ω₁) ↦ gluedWienerProcess t p.2)
      (stdWienerInfinitePi.prod stdWienerInfinitePi) :=
    ⟨⟨fun I ↦ (isBrownianReal_gluedWienerProcess.hasLaw I).comp
        MeasureTheory.measurePreserving_snd.hasLaw⟩,
      MeasureTheory.measurePreserving_snd.quasiMeasurePreserving.ae
        isBrownianReal_gluedWienerProcess.cont⟩
  have hfs : IndepFun (Prod.fst : Ω₁ × Ω₁ → Ω₁) Prod.snd
      (stdWienerInfinitePi.prod stdWienerInfinitePi) :=
    (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mpr (by simp [Measure.map_fst_prod, Measure.map_snd_prod])
  have hm_glued : Measurable (fun (w : Ω₁) (t : ℝ≥0) ↦ gluedWienerProcess t w) :=
    Measurable.of_eval measurable_gluedWienerProcess
  have hind : IndepFun (fun (p : Ω₁ × Ω₁) t ↦ gluedWienerProcess t p.1)
      (fun (p : Ω₁ × Ω₁) t ↦ gluedWienerProcess t p.2)
      (stdWienerInfinitePi.prod stdWienerInfinitePi) :=
    hfs.comp hm_glued hm_glued
  exact isBrownianReal_gluedWienerProcess.first_ray_knight_displacedLocalTime ha h1 h2 hind

end ProbabilityTheory

end
end
