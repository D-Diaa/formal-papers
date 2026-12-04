module

public import PaperLib.Combinatorics.Tiling.Lozenge.Lattice
public import PaperLib.Geometry.HyperbolicPolyhedra.PrismVolume
public import PaperLib.Probability.Moments.Isserlis
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lozenge Surface Tension, Admissible Continuum Heights, Obstacles, and Complex Slope

This module develops the continuum variational and complex-slope calculus for planar lozenge
tilings under standard Lean axioms:

1. **Slope triangles and asymmetric slope gauge**: defines the open liquid slope triangle
   `liquidSlopeTriangle` (`0 < s < 1`, `-1 < t < 0`, `0 < s + t`), the closed slope triangle
   `closedSlopeTriangle`, the three frozen vertices `frozenSlopeVertices = {(0, 0), (1, 0),
   (1, -1)}`, and the asymmetric continuum gauge `asymmetricSlopeGauge v = max 0 (max v.1
   (v.1 - v.2))` (`sup_{p ∈ closedSlopeTriangle} ⟨p, v⟩`).
2. **Admissible continuum heights, canonical obstacles, and unit-hexagon witness**: defines
   `IsAdmissibleHeight`, `admissibleExtensions`, `lowerObstacle`, `upperObstacle`, and
   `obstacleTrivialSet`; proves Rademacher admissibility for globally `asymmetricSlopeGauge`-bounded
   functions (`isAdmissibleHeight_of_asymmetricSlopeGauge`), obstacle sandwich bounds and
   trivial-set freezing, and an explicit continuum unit-hexagon witness with empty trivial set
   (`obstacleTrivialSet = ∅`).
3. **Lobachevsky surface tension and entropy functional**: defines `lozengeSurfaceTension` via
   `HyperbolicSurface.lobachevsky` and `lozengeEntropy`, proves reflection and boundary vanishing
   of `lozengeSurfaceTension` on `closedSlopeTriangle \ liquidSlopeTriangle`, and computes exact
   partial derivatives on `liquidSlopeTriangle`.
4. **Kenyon–Okounkov complex slope, characteristic map, and complex Burgers equivalence**: defines
   `complexSlopeOfGradient : ℝ × ℝ → ℂ` taking `liquidSlopeTriangle` into `{z : ℂ | z.im < 0}`,
   proves the argument characterizations `arg (f p) = -π p.1` and `arg (f p + 1) = π p.2` together
   with `log ‖f p + 1‖ = ∂₁σ(p)` and `log ‖f p‖ = ∂₂σ(p)`, proves global injectivity of
   `characteristicMap` on the liquid region, proves the equivalence between the Euler–Lagrange +
   curl-free PDE system and the complex Burgers equation `∂_s f + ∂_x f * (f / (f + 1)) = 0`, and
   records `KenyonOkounkovGFFConjecture`.

## Main declarations

- `Combinatorics.LozengeTiling.liquidSlopeTriangle`,
  `Combinatorics.LozengeTiling.closedSlopeTriangle`,
  `Combinatorics.LozengeTiling.frozenSlopeVertices`,
  `Combinatorics.LozengeTiling.asymmetricSlopeGauge`: slope triangles and support gauge.
- `Combinatorics.LozengeTiling.IsAdmissibleHeight`,
  `Combinatorics.LozengeTiling.admissibleExtensions`,
  `Combinatorics.LozengeTiling.lowerObstacle`, `Combinatorics.LozengeTiling.upperObstacle`,
  `Combinatorics.LozengeTiling.obstacleTrivialSet`,
  `Combinatorics.LozengeTiling.obstacleTrivialSet_continuumUnitHexagon_eq_empty`: continuum
  admissible heights, canonical obstacles, and non-degenerate hexagon witness.
- `Combinatorics.LozengeTiling.lozengeSurfaceTension`,
  `Combinatorics.LozengeTiling.lozengeEntropy`,
  `Combinatorics.LozengeTiling.lozengeSurfaceTension_eq_zero_of_boundary`,
  `Combinatorics.LozengeTiling.hasDerivAt_lozengeSurfaceTension_fst`,
  `Combinatorics.LozengeTiling.hasDerivAt_lozengeSurfaceTension_snd`: Lobachevsky surface tension,
  boundary vanishing, and gradient formulas.
- `Combinatorics.LozengeTiling.complexSlopeOfGradient`,
  `Combinatorics.LozengeTiling.characteristicSlope`,
  `Combinatorics.LozengeTiling.characteristicMap`,
  `Combinatorics.LozengeTiling.characteristicMap_injOn`,
  `Combinatorics.LozengeTiling.HasComplexBurgers`,
  `Combinatorics.LozengeTiling.hasComplexBurgers_iff_eulerLagrange`,
  `Combinatorics.LozengeTiling.KenyonOkounkovGFFConjecture`: Kenyon–Okounkov complex slope,
  characteristic injectivity, complex Burgers equivalence, and open GFF distribution conjecture.
-/

@[expose] public section

namespace Combinatorics.LozengeTiling

open Filter HyperbolicSurface MeasureTheory Real Set Topology

/-! ### 1. Slope Triangles and Asymmetric Continuum Gauge -/

/-- Open triangle of liquid continuum slopes:
`𝒯 = {(s, t) ∈ (0, 1) × (-1, 0) | 0 < s + t}`. -/
def liquidSlopeTriangle : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.1 < 1 ∧ -1 < p.2 ∧ p.2 < 0 ∧ 0 < p.1 + p.2}

/-- Closed triangle of admissible continuum slopes:
`𝒯̄ = {(s, t) ∈ [0, 1] × [-1, 0] | 0 ≤ s + t}`. -/
def closedSlopeTriangle : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 0 ∧ 0 ≤ p.1 + p.2}

/-- The three extreme frozen slope vertices `{(0, 0), (1, 0), (1, -1)}` of `closedSlopeTriangle`. -/
def frozenSlopeVertices : Set (ℝ × ℝ) :=
  {(0, 0), (1, 0), (1, -1)}

@[simp, grind =]
theorem mem_liquidSlopeTriangle {p : ℝ × ℝ} :
    p ∈ liquidSlopeTriangle ↔ 0 < p.1 ∧ p.1 < 1 ∧ -1 < p.2 ∧ p.2 < 0 ∧ 0 < p.1 + p.2 := Iff.rfl

@[simp, grind =]
theorem mem_closedSlopeTriangle {p : ℝ × ℝ} :
    p ∈ closedSlopeTriangle ↔ 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 0 ∧ 0 ≤ p.1 + p.2 := Iff.rfl

@[simp, grind =]
theorem mem_frozenSlopeVertices {p : ℝ × ℝ} :
    p ∈ frozenSlopeVertices ↔ p = (0, 0) ∨ p = (1, 0) ∨ p = (1, -1) := by
  simp [frozenSlopeVertices]

theorem liquidSlopeTriangle_subset_closedSlopeTriangle :
    liquidSlopeTriangle ⊆ closedSlopeTriangle := by
  rintro ⟨s, t⟩ ⟨h1, h2, h3, h4, h5⟩
  exact ⟨h1.le, h2.le, h3.le, h4.le, h5.le⟩

theorem frozenSlopeVertices_subset_closedSlopeTriangle :
    frozenSlopeVertices ⊆ closedSlopeTriangle := by
  rintro p (rfl | rfl | rfl) <;> simp [closedSlopeTriangle]

theorem isOpen_liquidSlopeTriangle : IsOpen liquidSlopeTriangle := by
  refine (isOpen_lt continuous_const continuous_fst).inter <|
    (isOpen_lt continuous_fst continuous_const).inter <|
    (isOpen_lt continuous_const continuous_snd).inter <|
    (isOpen_lt continuous_snd continuous_const).inter <|
    isOpen_lt continuous_const (continuous_fst.add continuous_snd)

theorem isClosed_closedSlopeTriangle : IsClosed closedSlopeTriangle := by
  refine (isClosed_le continuous_const continuous_fst).inter <|
    (isClosed_le continuous_fst continuous_const).inter <|
    (isClosed_le continuous_const continuous_snd).inter <|
    (isClosed_le continuous_snd continuous_const).inter <|
    isClosed_le continuous_const (continuous_fst.add continuous_snd)

theorem closure_liquidSlopeTriangle : closure liquidSlopeTriangle = closedSlopeTriangle := by
  refine Subset.antisymm
    (isClosed_closedSlopeTriangle.closure_subset_iff.mpr
      liquidSlopeTriangle_subset_closedSlopeTriangle) ?_
  rintro ⟨s, t⟩ ⟨hs0, hs1, ht1, ht0, hst⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  let η : ℝ := min (ε / 4) (1 / 2)
  have hη_pos : 0 < η := by positivity
  have hη_le1 : η ≤ 1 / 2 := min_le_right _ _
  have hη_leε : η ≤ ε / 4 := min_le_left _ _
  let q : ℝ × ℝ := ((1 - η) * s + η * (2 / 3), (1 - η) * t + η * (-1 / 3))
  refine ⟨q, ?_, ?_⟩
  · rw [mem_liquidSlopeTriangle]
    dsimp only [q]
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · rw [Prod.dist_eq]
    have hd1 : |s - q.1| ≤ 2 * η := by
      dsimp only [q]
      rw [show s - ((1 - η) * s + η * (2 / 3)) = η * (s - 2 / 3) by ring, abs_mul,
        abs_of_pos hη_pos]
      have habs : |s - 2 / 3| ≤ 2 := by rw [abs_le]; constructor <;> linarith
      nlinarith
    have hd2 : |t - q.2| ≤ 2 * η := by
      dsimp only [q]
      rw [show t - ((1 - η) * t + η * (-1 / 3)) = η * (t + 1 / 3) by ring, abs_mul,
        abs_of_pos hη_pos]
      have habs : |t + 1 / 3| ≤ 2 := by rw [abs_le]; constructor <;> linarith
      nlinarith
    have hmax : max (dist s q.1) (dist t q.2) ≤ 2 * η :=
      max_le (by simpa [Real.dist_eq] using hd1) (by simpa [Real.dist_eq] using hd2)
    linarith

/-- Asymmetric support gauge `ρ_+(v) = max 0 (max v.1 (v.1 - v.2))` of `closedSlopeTriangle`. -/
noncomputable def asymmetricSlopeGauge (v : ℝ × ℝ) : ℝ :=
  max 0 (max v.1 (v.1 - v.2))

theorem asymmetricSlopeGauge_def (v : ℝ × ℝ) :
    asymmetricSlopeGauge v = max 0 (max v.1 (v.1 - v.2)) := rfl

@[simp, grind =]
theorem asymmetricSlopeGauge_zero : asymmetricSlopeGauge 0 = 0 := by
  simp [asymmetricSlopeGauge_def]

theorem asymmetricSlopeGauge_nonneg (v : ℝ × ℝ) : 0 ≤ asymmetricSlopeGauge v :=
  le_max_left 0 _

/-- Support bound: `p.1 * v.1 + p.2 * v.2 ≤ asymmetricSlopeGauge v` for every
`p ∈ closedSlopeTriangle`. -/
theorem inner_le_asymmetricSlopeGauge {p : ℝ × ℝ} (hp : p ∈ closedSlopeTriangle) (v : ℝ × ℝ) :
    p.1 * v.1 + p.2 * v.2 ≤ asymmetricSlopeGauge v := by
  rcases hp with ⟨hs0, hs1, _, ht0, hst⟩
  rw [asymmetricSlopeGauge_def]
  have hid : p.1 * v.1 + p.2 * v.2 = (p.1 + p.2) * v.1 + (-p.2) * (v.1 - v.2) := by ring
  rw [hid]
  set M := max 0 (max v.1 (v.1 - v.2))
  have hv1 : v.1 ≤ M := (le_max_left _ _).trans (le_max_right 0 _)
  have hv12 : v.1 - v.2 ≤ M := (le_max_right _ _).trans (le_max_right 0 _)
  have hM0 : 0 ≤ M := le_max_left 0 _
  nlinarith

/-- Dual norm bound: `|p.1 * v.1 + p.2 * v.2| ≤ triangularRealNorm v` for every
`p ∈ closedSlopeTriangle`. -/
theorem abs_inner_le_triangularRealNorm {p : ℝ × ℝ} (hp : p ∈ closedSlopeTriangle) (v : ℝ × ℝ) :
    |p.1 * v.1 + p.2 * v.2| ≤ triangularRealNorm v := by
  have hle1 : asymmetricSlopeGauge v ≤ triangularRealNorm v := by
    rw [asymmetricSlopeGauge_def, triangularRealNorm_def]
    refine max_le (triangularRealNorm_nonneg v) (max_le ?_ ?_)
    · exact (le_abs_self v.1).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (le_abs_self (v.1 - v.2)).trans (le_max_right _ _)
  have hle2 : asymmetricSlopeGauge (-v) ≤ triangularRealNorm v := by
    rw [← triangularRealNorm_neg]
    rw [asymmetricSlopeGauge_def, triangularRealNorm_def]
    refine max_le (triangularRealNorm_nonneg (-v)) (max_le ?_ ?_)
    · exact (le_abs_self (-v).1).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (le_abs_self ((-v).1 - (-v).2)).trans (le_max_right _ _)
  rw [abs_le]
  refine ⟨?_, (inner_le_asymmetricSlopeGauge hp v).trans hle1⟩
  have hneg := (inner_le_asymmetricSlopeGauge hp (-v)).trans hle2
  simp only [Prod.fst_neg, Prod.snd_neg, mul_neg] at hneg
  linarith

theorem asymmetricSlopeGauge_le_triangularRealNorm (v : ℝ × ℝ) :
    asymmetricSlopeGauge v ≤ triangularRealNorm v := by
  rw [asymmetricSlopeGauge_def, triangularRealNorm_def]
  refine max_le (triangularRealNorm_nonneg v) (max_le ?_ ?_)
  · exact (le_abs_self v.1).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (le_abs_self (v.1 - v.2)).trans (le_max_right _ _)

theorem triangularRealNorm_le_two_mul_norm (v : ℝ × ℝ) :
    triangularRealNorm v ≤ 2 * ‖v‖ := by
  rw [triangularRealNorm_def, Prod.norm_def]
  simp only [Real.norm_eq_abs]
  have h1 : |v.1| ≤ max |v.1| |v.2| := le_max_left _ _
  have h2 : |v.2| ≤ max |v.1| |v.2| := le_max_right _ _
  have h3 : |v.1 - v.2| ≤ |v.1| + |v.2| := abs_sub _ _
  refine max_le ?_ (by linarith)
  linarith [abs_nonneg v.1]

/-! ### 2. Admissible Continuum Heights, Canonical Obstacles, and Hexagon Witness -/

/-- Coordinate partial-derivative pair `(∂_x H(u), ∂_s H(u))` via `fderiv ℝ H u`. -/
noncomputable def gradientPair (H : (ℝ × ℝ) → ℝ) (u : ℝ × ℝ) : ℝ × ℝ :=
  (fderiv ℝ H u (1, 0), fderiv ℝ H u (0, 1))

theorem gradientPair_def (H : (ℝ × ℝ) → ℝ) (u : ℝ × ℝ) :
    gradientPair H u = (fderiv ℝ H u (1, 0), fderiv ℝ H u (0, 1)) := rfl

@[simp, grind =]
theorem gradientPair_fst (H : (ℝ × ℝ) → ℝ) (u : ℝ × ℝ) :
    (gradientPair H u).1 = fderiv ℝ H u (1, 0) := rfl

@[simp, grind =]
theorem gradientPair_snd (H : (ℝ × ℝ) → ℝ) (u : ℝ × ℝ) :
    (gradientPair H u).2 = fderiv ℝ H u (0, 1) := rfl

/-- Continuum admissibility predicate on `R ⊆ ℝ × ℝ`: `1`-Lipschitz on `closure R` with respect to
`triangularRealNorm` and gradient in `closedSlopeTriangle` almost everywhere on `R`. -/
def IsAdmissibleHeight (R : Set (ℝ × ℝ)) (H : (ℝ × ℝ) → ℝ) : Prop :=
  (∀ u ∈ closure R, ∀ v ∈ closure R, |H u - H v| ≤ triangularRealNorm (u - v)) ∧
    ∀ᵐ u ∂(volume.restrict R), gradientPair H u ∈ closedSlopeTriangle

@[simp, grind =]
theorem isAdmissibleHeight_iff {R : Set (ℝ × ℝ)} {H : (ℝ × ℝ) → ℝ} :
    IsAdmissibleHeight R H ↔
      (∀ u ∈ closure R, ∀ v ∈ closure R, |H u - H v| ≤ triangularRealNorm (u - v)) ∧
        ∀ᵐ u ∂(volume.restrict R), gradientPair H u ∈ closedSlopeTriangle := Iff.rfl

/-- Class `Adm(R; h)` of admissible continuum height functions on `R` agreeing with `h` on
`frontier R`. -/
def admissibleExtensions (R : Set (ℝ × ℝ)) (h : (ℝ × ℝ) → ℝ) : Set ((ℝ × ℝ) → ℝ) :=
  {H | IsAdmissibleHeight R H ∧ ∀ w ∈ frontier R, H w = h w}

@[simp, grind =]
theorem mem_admissibleExtensions {R : Set (ℝ × ℝ)} {h H : (ℝ × ℝ) → ℝ} :
    H ∈ admissibleExtensions R h ↔
      IsAdmissibleHeight R H ∧ ∀ w ∈ frontier R, H w = h w := Iff.rfl

/-- Any function globally controlled by `asymmetricSlopeGauge` satisfies `IsAdmissibleHeight R H`
on every region `R ⊆ ℝ × ℝ`. -/
theorem isAdmissibleHeight_of_asymmetricSlopeGauge (R : Set (ℝ × ℝ)) {H : (ℝ × ℝ) → ℝ}
    (hH : ∀ u v : ℝ × ℝ, H u - H v ≤ asymmetricSlopeGauge (u - v)) :
    IsAdmissibleHeight R H := by
  have htri : ∀ u v : ℝ × ℝ, |H u - H v| ≤ triangularRealNorm (u - v) := by
    intro u v
    rw [abs_le]
    refine ⟨?_, (hH u v).trans (asymmetricSlopeGauge_le_triangularRealNorm (u - v))⟩
    have hvu := (hH v u).trans (asymmetricSlopeGauge_le_triangularRealNorm (v - u))
    rw [show v - u = -(u - v) by abel, triangularRealNorm_neg] at hvu
    linarith
  have hlip : LipschitzWith 2 H := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [Real.dist_eq, dist_eq_norm]
    exact_mod_cast (htri u v).trans (triangularRealNorm_le_two_mul_norm (u - v))
  refine ⟨fun u _ v _ ↦ htri u v, ?_⟩
  refine ae_restrict_of_ae ((hlip.ae_differentiableAt_of_real (μ := volume)).mono fun u hdiff ↦ ?_)
  have hdir : ∀ d : ℝ × ℝ, fderiv ℝ H u d ≤ asymmetricSlopeGauge d := by
    intro d
    have htend : Tendsto (fun t : ℝ ↦ t⁻¹ • (H (u + t • d) - H u))
        (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ H u d)) := by
      have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      refine hdiff.hasFDerivAt.hasFDerivWithinAt.lim (s := Set.univ)
        (by simpa using hid.smul_const d)
        (Eventually.of_forall fun _ ↦ trivial) ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    refine le_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hstep := hH (u + t • d) u
    rw [add_sub_cancel_left] at hstep
    have hscale : asymmetricSlopeGauge (t • d) = asymmetricSlopeGauge d * t := by
      rw [asymmetricSlopeGauge_def, asymmetricSlopeGauge_def, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, smul_eq_mul, show t * d.1 - t * d.2 = (d.1 - d.2) * t by ring,
        mul_comm t d.1, max_mul_of_nonneg _ _ ht.le, zero_mul, max_mul_of_nonneg _ _ ht.le]
    rw [smul_eq_mul]
    exact (inv_mul_le_iff₀ ht).mpr (by rw [mul_comm]; exact hstep.trans_eq hscale)
  have hx_pos := hdir (1, 0)
  have hx_neg := hdir (-1, 0)
  have hs_pos := hdir (0, 1)
  have hs_neg := hdir (0, -1)
  have hxs_neg := hdir (-1, -1)
  simp only [asymmetricSlopeGauge_def] at hx_pos hx_neg hs_pos hs_neg hxs_neg
  have hneg10 : (-1, (0 : ℝ)) = -((1 : ℝ), (0 : ℝ)) := by ext <;> simp
  have hneg01 : ((0 : ℝ), (-1 : ℝ)) = -((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have hneg11 : ((-1 : ℝ), (-1 : ℝ)) = -((1 : ℝ), (0 : ℝ)) - ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hneg10, map_neg] at hx_neg
  rw [hneg01, map_neg] at hs_neg
  rw [hneg11, map_sub, map_neg] at hxs_neg
  norm_num at hx_pos hx_neg hs_pos hs_neg hxs_neg
  rw [mem_closedSlopeTriangle, gradientPair_fst, gradientPair_snd]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Canonical lower obstacle `m(u) = inf {H(u) | H ∈ Adm(R; h)}`. -/
noncomputable def lowerObstacle (R : Set (ℝ × ℝ)) (h : (ℝ × ℝ) → ℝ) (u : ℝ × ℝ) : ℝ :=
  sInf ((fun H : (ℝ × ℝ) → ℝ ↦ H u) '' admissibleExtensions R h)

/-- Canonical upper obstacle `M(u) = sup {H(u) | H ∈ Adm(R; h)}`. -/
noncomputable def upperObstacle (R : Set (ℝ × ℝ)) (h : (ℝ × ℝ) → ℝ) (u : ℝ × ℝ) : ℝ :=
  sSup ((fun H : (ℝ × ℝ) → ℝ ↦ H u) '' admissibleExtensions R h)

/-- The obstacle trivial set `{z ∈ R | m(z) = M(z)}`. -/
def obstacleTrivialSet (R : Set (ℝ × ℝ)) (h : (ℝ × ℝ) → ℝ) : Set (ℝ × ℝ) :=
  {z ∈ R | lowerObstacle R h z = upperObstacle R h z}

@[simp, grind =]
theorem mem_obstacleTrivialSet {R : Set (ℝ × ℝ)} {h : (ℝ × ℝ) → ℝ} {z : ℝ × ℝ} :
    z ∈ obstacleTrivialSet R h ↔ z ∈ R ∧ lowerObstacle R h z = upperObstacle R h z := Iff.rfl

private lemma bddBelow_and_bddAbove_eval_admissible {R : Set (ℝ × ℝ)} {h : (ℝ × ℝ) → ℝ}
    (hfront : (frontier R).Nonempty) {u : ℝ × ℝ} (hu : u ∈ closure R) :
    BddBelow ((fun H : (ℝ × ℝ) → ℝ ↦ H u) '' admissibleExtensions R h) ∧
      BddAbove ((fun H : (ℝ × ℝ) → ℝ ↦ H u) '' admissibleExtensions R h) := by
  obtain ⟨w₀, hw₀⟩ := hfront
  have hw₀_cl : w₀ ∈ closure R := hw₀.1
  refine ⟨⟨h w₀ - triangularRealNorm (u - w₀), ?_⟩, ⟨h w₀ + triangularRealNorm (u - w₀), ?_⟩⟩
  · rintro _ ⟨H, ⟨hAdm, hbd⟩, rfl⟩
    have h1 := (abs_le.mp (hAdm.1 u hu w₀ hw₀_cl)).1
    rw [hbd w₀ hw₀] at h1
    linarith
  · rintro _ ⟨H, ⟨hAdm, hbd⟩, rfl⟩
    have h2 := (abs_le.mp (hAdm.1 u hu w₀ hw₀_cl)).2
    rw [hbd w₀ hw₀] at h2
    linarith

/-- Sandwich inequality `m(u) ≤ H(u) ≤ M(u)` for every `H ∈ Adm(R; h)` and `u ∈ closure R` when
`frontier R` is nonempty. -/
theorem lowerObstacle_le_and_le_upperObstacle {R : Set (ℝ × ℝ)} {h H : (ℝ × ℝ) → ℝ}
    (hfront : (frontier R).Nonempty) (hH : H ∈ admissibleExtensions R h)
    {u : ℝ × ℝ} (hu : u ∈ closure R) :
    lowerObstacle R h u ≤ H u ∧ H u ≤ upperObstacle R h u := by
  obtain ⟨hbddB, hbddA⟩ := bddBelow_and_bddAbove_eval_admissible (h := h) hfront hu
  exact ⟨csInf_le hbddB ⟨H, hH, rfl⟩, le_csSup hbddA ⟨H, hH, rfl⟩⟩

/-- Boundary agreement `m(w) = h(w) = M(w)` on `frontier R` whenever `Adm(R; h)` is nonempty. -/
theorem obstacles_eq_on_frontier {R : Set (ℝ × ℝ)} {h : (ℝ × ℝ) → ℝ}
    (hne : (admissibleExtensions R h).Nonempty) {w : ℝ × ℝ} (hw : w ∈ frontier R) :
    lowerObstacle R h w = h w ∧ upperObstacle R h w = h w := by
  have himg : ((fun H : (ℝ × ℝ) → ℝ ↦ H w) '' admissibleExtensions R h) = {h w} := by
    ext y
    simp only [mem_image, mem_singleton_iff]
    refine ⟨fun ⟨H, hH, hHy⟩ ↦ hHy ▸ hH.2 w hw, fun hy ↦ ?_⟩
    obtain ⟨H₀, hH₀⟩ := hne
    exact ⟨H₀, hH₀, (hH₀.2 w hw).trans hy.symm⟩
  simp [lowerObstacle, upperObstacle, himg]

/-- Every admissible extension is uniquely frozen to `m(z) = M(z)` on `obstacleTrivialSet R h`. -/
theorem eq_on_obstacleTrivialSet {R : Set (ℝ × ℝ)} {h H : (ℝ × ℝ) → ℝ}
    (hfront : (frontier R).Nonempty) (hH : H ∈ admissibleExtensions R h)
    {z : ℝ × ℝ} (hz : z ∈ obstacleTrivialSet R h) :
    H z = lowerObstacle R h z ∧ H z = upperObstacle R h z := by
  have hb := lowerObstacle_le_and_le_upperObstacle hfront hH (subset_closure hz.1)
  exact ⟨by linarith [hz.2, hb.1, hb.2], by linarith [hz.2, hb.1, hb.2]⟩

/-- Continuum open unit hexagon `{u : ℝ × ℝ | triangularRealNorm u < 1}`. -/
def continuumUnitHexagon : Set (ℝ × ℝ) :=
  {u | triangularRealNorm u < 1}

/-- Explicit lower-obstacle witness `u ↦ max 0 (max u.1 (u.1 - u.2))` on `continuumUnitHexagon`. -/
noncomputable def hexagonLowerWitness (u : ℝ × ℝ) : ℝ :=
  max 0 (max u.1 (u.1 - u.2))

/-- Explicit upper-obstacle witness `u ↦ min 1 (min (u.1 + 1) (u.1 - u.2 + 1))` on
`continuumUnitHexagon`. -/
noncomputable def hexagonUpperWitness (u : ℝ × ℝ) : ℝ :=
  min 1 (min (u.1 + 1) (u.1 - u.2 + 1))

private lemma continuous_triangularRealNorm : Continuous triangularRealNorm := by
  rw [show triangularRealNorm = fun u : ℝ × ℝ ↦ max (max |u.1| |u.2|) |u.1 - u.2| from
    funext triangularRealNorm_def]
  exact ((continuous_fst.abs.max continuous_snd.abs).max (continuous_fst.sub continuous_snd).abs)

private lemma isOpen_continuumUnitHexagon : IsOpen continuumUnitHexagon :=
  isOpen_lt continuous_triangularRealNorm continuous_const

private lemma closure_continuumUnitHexagon_subset :
    closure continuumUnitHexagon ⊆ {u | triangularRealNorm u ≤ 1} :=
  (isClosed_le continuous_triangularRealNorm continuous_const).closure_subset_iff.mpr fun _ hu ↦
    hu.le

private lemma frontier_continuumUnitHexagon_eq :
    ∀ w ∈ frontier continuumUnitHexagon, triangularRealNorm w = 1 := by
  intro w hw
  have hle : triangularRealNorm w ≤ 1 := closure_continuumUnitHexagon_subset hw.1
  have hnlt : ¬ triangularRealNorm w < 1 := by
    have hnot : w ∉ interior continuumUnitHexagon := hw.2
    rwa [isOpen_continuumUnitHexagon.interior_eq] at hnot
  linarith

/-- Non-degeneracy witness: on `continuumUnitHexagon` with boundary data `hexagonLowerWitness`,
`admissibleExtensions` is nonempty (containing both `hexagonLowerWitness` and
`hexagonUpperWitness`), `lowerObstacle z < upperObstacle z` everywhere on `continuumUnitHexagon`,
and `obstacleTrivialSet continuumUnitHexagon hexagonLowerWitness = ∅`. -/
theorem obstacleTrivialSet_continuumUnitHexagon_eq_empty :
    hexagonLowerWitness ∈ admissibleExtensions continuumUnitHexagon hexagonLowerWitness ∧
      hexagonUpperWitness ∈ admissibleExtensions continuumUnitHexagon hexagonLowerWitness ∧
      (∀ z ∈ continuumUnitHexagon,
        lowerObstacle continuumUnitHexagon hexagonLowerWitness z <
          upperObstacle continuumUnitHexagon hexagonLowerWitness z) ∧
      obstacleTrivialSet continuumUnitHexagon hexagonLowerWitness = ∅ := by
  have hbd_eq : ∀ w : ℝ × ℝ, triangularRealNorm w = 1 →
      hexagonUpperWitness w = hexagonLowerWitness w := by
    intro w hw
    unfold hexagonUpperWitness hexagonLowerWitness
    have hw_def : max (max |w.1| |w.2|) |w.1 - w.2| = 1 := by
      rwa [← triangularRealNorm_def]
    have hw1 : |w.1| ≤ 1 := ((le_max_left _ _).trans (le_max_left _ _)).trans hw_def.le
    have hw2 : |w.2| ≤ 1 := ((le_max_right _ _).trans (le_max_left _ _)).trans hw_def.le
    have hw3 : |w.1 - w.2| ≤ 1 := (le_max_right _ _).trans hw_def.le
    have htri : |w.1| = 1 ∨ |w.2| = 1 ∨ |w.1 - w.2| = 1 := by
      by_contra hnot
      rw [not_or, not_or] at hnot
      rcases hnot with ⟨hne1, hne2, hne3⟩
      have hlt1 : |w.1| < 1 := lt_of_le_of_ne hw1 hne1
      have hlt2 : |w.2| < 1 := lt_of_le_of_ne hw2 hne2
      have hlt3 : |w.1 - w.2| < 1 := lt_of_le_of_ne hw3 hne3
      have hlt : max (max |w.1| |w.2|) |w.1 - w.2| < 1 := max_lt (max_lt hlt1 hlt2) hlt3
      linarith
    rw [abs_le] at hw1 hw2 hw3
    rcases htri with h1 | h2 | h3
    · rcases eq_or_eq_neg_of_abs_eq h1 with h1' | h1'
      · rw [min_eq_left (le_min (by linarith) (by linarith)),
          max_eq_right (le_max_of_le_left (by linarith)), max_eq_left (by linarith), h1']
      · rw [min_eq_right (le_trans (min_le_left _ _) (by linarith)),
          min_eq_left (by linarith),
          max_eq_left (max_le (by linarith) (by linarith))]
        linarith
    · rcases eq_or_eq_neg_of_abs_eq h2 with h2' | h2'
      · rw [min_eq_right (le_trans (min_le_right _ _) (by linarith)),
          min_eq_right (by linarith),
          max_eq_right (le_max_of_le_left (by linarith)), max_eq_left (by linarith)]
        linarith
      · rw [min_eq_right (le_trans (min_le_left _ _) (by linarith)),
          min_eq_left (by linarith),
          max_eq_right (le_max_of_le_right (by linarith)), max_eq_right (by linarith)]
        linarith
    · rcases eq_or_eq_neg_of_abs_eq h3 with h3' | h3'
      · rw [min_eq_left (le_min (by linarith) (by linarith)),
          max_eq_right (le_max_of_le_right (by linarith)), max_eq_right (by linarith), h3']
      · rw [min_eq_right (le_trans (min_le_right _ _) (by linarith)),
          min_eq_right (by linarith),
          max_eq_left (max_le (by linarith) (by linarith))]
        linarith
  have hAdmL : IsAdmissibleHeight continuumUnitHexagon hexagonLowerWitness := by
    refine isAdmissibleHeight_of_asymmetricSlopeGauge _ fun u v ↦ ?_
    unfold hexagonLowerWitness asymmetricSlopeGauge
    simp only [max_def, Prod.fst_sub, Prod.snd_sub]
    split_ifs <;> linarith
  have hAdmU : IsAdmissibleHeight continuumUnitHexagon hexagonUpperWitness := by
    refine isAdmissibleHeight_of_asymmetricSlopeGauge _ fun u v ↦ ?_
    unfold hexagonUpperWitness asymmetricSlopeGauge
    simp only [min_def, max_def, Prod.fst_sub, Prod.snd_sub]
    split_ifs <;> linarith
  have hmemL : hexagonLowerWitness ∈
      admissibleExtensions continuumUnitHexagon hexagonLowerWitness := ⟨hAdmL, fun _ _ ↦ rfl⟩
  have hmemU : hexagonUpperWitness ∈
      admissibleExtensions continuumUnitHexagon hexagonLowerWitness :=
    ⟨hAdmU, fun w hw ↦ hbd_eq w (frontier_continuumUnitHexagon_eq w hw)⟩
  have hfront_ne : (frontier continuumUnitHexagon).Nonempty := by
    refine ⟨(1, 0), ?_, ?_⟩
    · rw [Metric.mem_closure_iff]
      intro ε hε
      let δ := min (ε / 2) (1 / 2)
      have hδ : 0 < δ := by positivity
      have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
      refine ⟨(1 - δ, 0), ?_, ?_⟩
      · change triangularRealNorm (1 - δ, 0) < 1
        rw [triangularRealNorm_mk, sub_zero, abs_zero]
        have hpos1 : |1 - δ| = 1 - δ := abs_of_nonneg (by linarith)
        rw [hpos1]
        exact max_lt (max_lt (by linarith) zero_lt_one) (by linarith)
      · rw [Prod.dist_eq, Real.dist_eq, dist_self]
        have hd : |(1 : ℝ) - (1 - δ)| = δ := by ring_nf; exact abs_of_pos hδ
        rw [hd, max_eq_left hδ.le]
        linarith [min_le_left (ε / 2) (1 / 2)]
    · rw [isOpen_continuumUnitHexagon.interior_eq]
      change ¬ triangularRealNorm (1, 0) < 1
      simp [triangularRealNorm_mk]
  have hstrict : ∀ z ∈ continuumUnitHexagon,
      lowerObstacle continuumUnitHexagon hexagonLowerWitness z <
        upperObstacle continuumUnitHexagon hexagonLowerWitness z := by
    intro z hz
    have hcl : z ∈ closure continuumUnitHexagon := subset_closure hz
    have hL := (lowerObstacle_le_and_le_upperObstacle hfront_ne hmemL hcl).1
    have hU := (lowerObstacle_le_and_le_upperObstacle hfront_ne hmemU hcl).2
    have hz_lt : triangularRealNorm z < 1 := hz
    rw [triangularRealNorm_def] at hz_lt
    have hz1 : |z.1| < 1 := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hz_lt
    have hz2 : |z.2| < 1 := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hz_lt
    have hz3 : |z.1 - z.2| < 1 := (le_max_right _ _).trans_lt hz_lt
    rw [abs_lt] at hz1 hz2 hz3
    have hLU : hexagonLowerWitness z < hexagonUpperWitness z := by
      unfold hexagonLowerWitness hexagonUpperWitness
      refine max_lt (lt_min zero_lt_one (lt_min (by linarith) (by linarith)))
        (max_lt (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
          (lt_min (by linarith) (lt_min (by linarith) (by linarith))))
    linarith
  refine ⟨hmemL, hmemU, hstrict, ?_⟩
  ext z
  simp only [mem_obstacleTrivialSet, mem_empty_iff_false, iff_false, not_and]
  exact fun hz ↦ (hstrict z hz).ne

/-! ### 3. Lobachevsky Surface Tension and Entropy Functional -/

/-- Lozenge-tiling **surface tension** `σ : ℝ × ℝ → ℝ` defined via `HyperbolicSurface.lobachevsky`:
`σ(s, t) = π⁻¹ (Λ(π(1 - s)) + Λ(-π t) + Λ(π(s + t)))` on `closedSlopeTriangle`, and `0` outside. -/
noncomputable def lozengeSurfaceTension (p : ℝ × ℝ) : ℝ := by
  classical
  exact if p ∈ closedSlopeTriangle then
    (Real.pi)⁻¹ *
      (lobachevsky (Real.pi * (1 - p.1)) + lobachevsky (-Real.pi * p.2) +
        lobachevsky (Real.pi * (p.1 + p.2)))
  else 0

theorem lozengeSurfaceTension_of_mem {p : ℝ × ℝ} (hp : p ∈ closedSlopeTriangle) :
    lozengeSurfaceTension p =
      (Real.pi)⁻¹ *
        (lobachevsky (Real.pi * (1 - p.1)) + lobachevsky (-Real.pi * p.2) +
          lobachevsky (Real.pi * (p.1 + p.2))) := by
  classical
  change (if p ∈ closedSlopeTriangle then _ else 0) = _
  exact ite_eq_left hp

@[simp, grind =]
theorem lozengeSurfaceTension_of_notMem {p : ℝ × ℝ} (hp : p ∉ closedSlopeTriangle) :
    lozengeSurfaceTension p = 0 := by
  classical
  change (if p ∈ closedSlopeTriangle then _ else 0) = 0
  exact ite_eq_right hp

/-- Macroscopic **entropy functional** `ℰ(H) = ∫_{z ∈ R} σ(∇H(z)) dz`. -/
noncomputable def lozengeEntropy (R : Set (ℝ × ℝ)) (H : (ℝ × ℝ) → ℝ) : ℝ :=
  ∫ z in R, lozengeSurfaceTension (gradientPair H z)

theorem lozengeEntropy_def (R : Set (ℝ × ℝ)) (H : (ℝ × ℝ) → ℝ) :
    lozengeEntropy R H = ∫ z in R, lozengeSurfaceTension (gradientPair H z) := rfl

private lemma intervalIntegrable_log_two_sin' (a b : ℝ) :
    IntervalIntegrable (fun t ↦ Real.log |2 * Real.sin t|) volume a b := by
  rw [show (fun t ↦ Real.log |2 * Real.sin t|) = fun t ↦ Real.log (2 * Real.sin t) from
    funext fun _ ↦ Real.log_abs _]
  exact (AnalyticOnNhd.mul (analyticOnNhd_const (v := (2 : ℝ)))
    Real.analyticOnNhd_sin).meromorphicOn.intervalIntegrable_log

private lemma intervalIntegrable_log_two_cos' (a b : ℝ) :
    IntervalIntegrable (fun t ↦ Real.log |2 * Real.cos t|) volume a b := by
  rw [show (fun t ↦ Real.log |2 * Real.cos t|) = fun t ↦ Real.log (2 * Real.cos t) from
    funext fun _ ↦ Real.log_abs _]
  exact (AnalyticOnNhd.mul (analyticOnNhd_const (v := (2 : ℝ)))
    Real.analyticOnNhd_cos).meromorphicOn.intervalIntegrable_log

/-- Periodicity/vanishing `lobachevsky Real.pi = 0` via the duplication identity on `(0, π / 2)`. -/
@[simp, grind =]
theorem lobachevsky_pi : lobachevsky Real.pi = 0 := by
  let g : ℝ → ℝ := fun t ↦ Real.log |2 * Real.sin t|
  have hpi_half : (∫ t in (Real.pi / 2)..Real.pi, g t) = ∫ t in (0 : ℝ)..(Real.pi / 2), g t := by
    have h1 := intervalIntegral.integral_comp_sub_left g Real.pi
      (a := Real.pi / 2) (b := Real.pi)
    have hfun : (fun t ↦ g (Real.pi - t)) = g := funext fun t ↦ by simp [g, Real.sin_pi_sub]
    rw [hfun, sub_self, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at h1
    exact h1
  have hsplit : (∫ t in (0 : ℝ)..Real.pi, g t) = 2 * ∫ t in (0 : ℝ)..(Real.pi / 2), g t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_log_two_sin' 0 (Real.pi / 2))
      (intervalIntegrable_log_two_sin' (Real.pi / 2) Real.pi), hpi_half, two_mul]
  have hmul : (∫ t in (0 : ℝ)..(Real.pi / 2), g (2 * t)) =
      ∫ t in (0 : ℝ)..(Real.pi / 2), g t := by
    have hcomp := intervalIntegral.integral_comp_mul_left (f := g) (a := 0) (b := Real.pi / 2)
      (by norm_num : (2 : ℝ) ≠ 0)
    rw [mul_zero, show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring, smul_eq_mul, hsplit] at hcomp
    linarith
  have hcos_eq : (∫ t in (0 : ℝ)..(Real.pi / 2), Real.log |2 * Real.cos t|) =
      ∫ t in (0 : ℝ)..(Real.pi / 2), g t := by
    have h1 := intervalIntegral.integral_comp_sub_left g (Real.pi / 2)
      (a := 0) (b := Real.pi / 2)
    have hfun : (fun t ↦ g (Real.pi / 2 - t)) = fun t ↦ Real.log |2 * Real.cos t| :=
      funext fun t ↦ by simp [g, Real.sin_pi_div_two_sub]
    rw [hfun, sub_self, sub_zero] at h1
    exact h1
  have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) (Real.pi / 2) →
      g (2 * t) = g t + Real.log |2 * Real.cos t| := by
    have hfin : ({0, Real.pi / 2} : Set ℝ).Finite := by simp
    filter_upwards [compl_mem_ae_iff.mpr (hfin.measure_zero volume)] with t ht hmem
    rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hmem
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
    have ht_lt : t < Real.pi / 2 := lt_of_le_of_ne hmem.2 ht.2
    have hsin : 0 < Real.sin t :=
      Real.sin_pos_of_pos_of_lt_pi hmem.1 (by linarith [Real.pi_pos])
    have hcos : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hmem.1, Real.pi_pos], ht_lt⟩
    dsimp only [g]
    rw [show 2 * Real.sin (2 * t) = (2 * Real.sin t) * (2 * Real.cos t) by
      rw [Real.sin_two_mul]; ring, abs_mul,
      Real.log_mul (abs_pos.mpr (by positivity)).ne' (abs_pos.mpr (by positivity)).ne']
  have hdup : (∫ t in (0 : ℝ)..(Real.pi / 2), g (2 * t)) =
      2 * ∫ t in (0 : ℝ)..(Real.pi / 2), g t := by
    rw [intervalIntegral.integral_congr_ae hae,
      intervalIntegral.integral_add (intervalIntegrable_log_two_sin' 0 (Real.pi / 2))
        (intervalIntegrable_log_two_cos' 0 (Real.pi / 2)),
      hcos_eq, two_mul]
  have hzero_half : (∫ t in (0 : ℝ)..(Real.pi / 2), g t) = 0 := by linarith [hmul, hdup]
  rw [lobachevsky_def]
  change -(∫ t in (0 : ℝ)..Real.pi, g t) = 0
  rw [hsplit, hzero_half, mul_zero, neg_zero]

/-- Reflection identity `lobachevsky (Real.pi - θ) = -lobachevsky θ` for all `θ : ℝ`. -/
theorem lobachevsky_pi_sub (θ : ℝ) : lobachevsky (Real.pi - θ) = -lobachevsky θ := by
  let g : ℝ → ℝ := fun t ↦ Real.log |2 * Real.sin t|
  have h1 := intervalIntegral.integral_comp_sub_left g Real.pi (a := Real.pi - θ) (b := Real.pi)
  have hfun : (fun t ↦ g (Real.pi - t)) = g := funext fun t ↦ by simp [g, Real.sin_pi_sub]
  rw [hfun, sub_self, show Real.pi - (Real.pi - θ) = θ by ring] at h1
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_log_two_sin' 0 (Real.pi - θ))
    (intervalIntegrable_log_two_sin' (Real.pi - θ) Real.pi)
  have hpi0 : (∫ t in (0 : ℝ)..Real.pi, g t) = 0 := by
    have := lobachevsky_pi
    rw [lobachevsky_def, neg_eq_zero] at this
    exact this
  rw [lobachevsky_def, lobachevsky_def]
  change -(∫ t in (0 : ℝ)..(Real.pi - θ), g t) = - -(∫ t in (0 : ℝ)..θ, g t)
  linarith

/-- Surface tension vanishes identically on the boundary `closedSlopeTriangle \ liquidSlopeTriangle`
(hence everywhere outside `liquidSlopeTriangle`). -/
theorem lozengeSurfaceTension_eq_zero_of_boundary {p : ℝ × ℝ}
    (hp : p ∈ closedSlopeTriangle \ liquidSlopeTriangle) :
    lozengeSurfaceTension p = 0 := by
  rcases hp with ⟨hmem, hnot⟩
  rw [lozengeSurfaceTension_of_mem hmem]
  rcases hmem with ⟨hs0, hs1, ht1, ht0, hst⟩
  rw [mem_liquidSlopeTriangle] at hnot
  have hcases : p.1 = 0 ∨ p.1 = 1 ∨ p.2 = -1 ∨ p.2 = 0 ∨ p.1 + p.2 = 0 := by
    by_contra hc
    push Not at hc
    exact hnot ⟨lt_of_le_of_ne hs0 hc.1.symm, lt_of_le_of_ne hs1 hc.2.1,
      lt_of_le_of_ne ht1 hc.2.2.1.symm, lt_of_le_of_ne ht0 hc.2.2.2.1,
      lt_of_le_of_ne hst hc.2.2.2.2.symm⟩
  rcases hcases with h | h | h | h | h
  · have ht : p.2 = 0 := by linarith
    rw [h, ht]; simp [lobachevsky_pi]
  · rw [h]
    have harg : Real.pi * (1 + p.2) = Real.pi - (-Real.pi * p.2) := by ring
    rw [sub_self, mul_zero, lobachevsky_zero, zero_add, harg, lobachevsky_pi_sub]
    ring
  · have hs : p.1 = 1 := by linarith
    rw [hs, h]; simp [lobachevsky_pi]
  · rw [h]
    have harg : Real.pi * (1 - p.1) = Real.pi - Real.pi * p.1 := by ring
    rw [mul_zero, lobachevsky_zero, add_zero, add_zero, harg, lobachevsky_pi_sub]
    ring
  · have harg : Real.pi * (1 - p.1) = Real.pi - (-Real.pi * p.2) := by
      have hp1 : p.1 = -p.2 := by linarith
      rw [hp1]; ring
    rw [h, mul_zero, lobachevsky_zero, add_zero, harg, lobachevsky_pi_sub]
    ring

/-- First partial derivative of `lozengeSurfaceTension` on `liquidSlopeTriangle`:
`∂₁σ(s, t) = log (sin(π(1 - s)) / sin(π(s + t)))`. -/
theorem hasDerivAt_lozengeSurfaceTension_fst {p : ℝ × ℝ} (hp : p ∈ liquidSlopeTriangle) :
    HasDerivAt (fun s ↦ lozengeSurfaceTension (s, p.2))
      (Real.log (Real.sin (Real.pi * (1 - p.1)) / Real.sin (Real.pi * (p.1 + p.2)))) p.1 := by
  rcases hp with ⟨hs0, hs1, ht1, ht0, hst⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha1 : Real.pi * (1 - p.1) ∈ Ioo 0 Real.pi := ⟨by nlinarith, by nlinarith⟩
  have ha3 : Real.pi * (p.1 + p.2) ∈ Ioo 0 Real.pi := ⟨by nlinarith, by nlinarith⟩
  have hd1 : HasDerivAt (fun s : ℝ ↦ lobachevsky (Real.pi * (1 - s)))
      (Real.log (2 * Real.sin (Real.pi * (1 - p.1))) * Real.pi) p.1 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * (1 - s)) (-Real.pi) p.1 := by
      simpa using ((hasDerivAt_const p.1 (1 : ℝ)).sub (hasDerivAt_id p.1)).const_mul Real.pi
    exact (HasDerivAt.comp p.1 (hasDerivAt_lobachevsky ha1) hlin).congr_deriv (by ring)
  have hd3 : HasDerivAt (fun s : ℝ ↦ lobachevsky (Real.pi * (s + p.2)))
      (-Real.log (2 * Real.sin (Real.pi * (p.1 + p.2))) * Real.pi) p.1 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * (s + p.2)) Real.pi p.1 := by
      simpa using ((hasDerivAt_id p.1).add (hasDerivAt_const p.1 p.2)).const_mul Real.pi
    exact ((hasDerivAt_lobachevsky ha3).comp p.1 hlin).congr_deriv rfl
  have hsum := ((hd1.add (hasDerivAt_const p.1 (lobachevsky (-Real.pi * p.2)))).add hd3).const_mul
    (Real.pi)⁻¹
  have hev : (fun s : ℝ ↦ lozengeSurfaceTension (s, p.2)) =ᶠ[𝓝 p.1]
      fun s : ℝ ↦ (Real.pi)⁻¹ *
        (lobachevsky (Real.pi * (1 - s)) + lobachevsky (-Real.pi * p.2) +
          lobachevsky (Real.pi * (s + p.2))) := by
    have hnhd : {s : ℝ | (s, p.2) ∈ liquidSlopeTriangle} ∈ 𝓝 p.1 :=
      (isOpen_liquidSlopeTriangle.preimage (continuous_id.prodMk continuous_const)).mem_nhds
        ⟨hs0, hs1, ht1, ht0, hst⟩
    filter_upwards [hnhd] with s hs
    exact lozengeSurfaceTension_of_mem (liquidSlopeTriangle_subset_closedSlopeTriangle hs)
  refine (hsum.congr_of_eventuallyEq hev).congr_deriv ?_
  have hsin1 : 0 < Real.sin (Real.pi * (1 - p.1)) := Real.sin_pos_of_pos_of_lt_pi ha1.1 ha1.2
  have hsin3 : 0 < Real.sin (Real.pi * (p.1 + p.2)) := Real.sin_pos_of_pos_of_lt_pi ha3.1 ha3.2
  rw [Real.log_mul two_ne_zero hsin1.ne', Real.log_mul two_ne_zero hsin3.ne',
    Real.log_div hsin1.ne' hsin3.ne']
  field_simp [hpi.ne']
  ring

/-- Second partial derivative of `lozengeSurfaceTension` on `liquidSlopeTriangle`:
`∂₂σ(s, t) = log (sin(-π t) / sin(π(s + t)))`. -/
theorem hasDerivAt_lozengeSurfaceTension_snd {p : ℝ × ℝ} (hp : p ∈ liquidSlopeTriangle) :
    HasDerivAt (fun t ↦ lozengeSurfaceTension (p.1, t))
      (Real.log (Real.sin (-Real.pi * p.2) / Real.sin (Real.pi * (p.1 + p.2)))) p.2 := by
  rcases hp with ⟨hs0, hs1, ht1, ht0, hst⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha2 : -Real.pi * p.2 ∈ Ioo 0 Real.pi := ⟨by nlinarith, by nlinarith⟩
  have ha3 : Real.pi * (p.1 + p.2) ∈ Ioo 0 Real.pi := ⟨by nlinarith, by nlinarith⟩
  have hd2 : HasDerivAt (fun t : ℝ ↦ lobachevsky (-Real.pi * t))
      (Real.log (2 * Real.sin (-Real.pi * p.2)) * Real.pi) p.2 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ -Real.pi * t) (-Real.pi) p.2 := by
      simpa using (hasDerivAt_id p.2).const_mul (-Real.pi)
    exact (HasDerivAt.comp p.2 (hasDerivAt_lobachevsky ha2) hlin).congr_deriv (by ring)
  have hd3 : HasDerivAt (fun t : ℝ ↦ lobachevsky (Real.pi * (p.1 + t)))
      (-Real.log (2 * Real.sin (Real.pi * (p.1 + p.2))) * Real.pi) p.2 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ Real.pi * (p.1 + t)) Real.pi p.2 := by
      simpa using ((hasDerivAt_const p.2 p.1).add (hasDerivAt_id p.2)).const_mul Real.pi
    exact ((hasDerivAt_lobachevsky ha3).comp p.2 hlin).congr_deriv rfl
  have hsum := (((hasDerivAt_const p.2 (lobachevsky (Real.pi * (1 - p.1)))).add hd2).add
    hd3).const_mul (Real.pi)⁻¹
  have hev : (fun t : ℝ ↦ lozengeSurfaceTension (p.1, t)) =ᶠ[𝓝 p.2]
      fun t : ℝ ↦ (Real.pi)⁻¹ *
        (lobachevsky (Real.pi * (1 - p.1)) + lobachevsky (-Real.pi * t) +
          lobachevsky (Real.pi * (p.1 + t))) := by
    have hnhd : {t : ℝ | (p.1, t) ∈ liquidSlopeTriangle} ∈ 𝓝 p.2 :=
      (isOpen_liquidSlopeTriangle.preimage (continuous_const.prodMk continuous_id)).mem_nhds
        ⟨hs0, hs1, ht1, ht0, hst⟩
    filter_upwards [hnhd] with t ht
    exact lozengeSurfaceTension_of_mem (liquidSlopeTriangle_subset_closedSlopeTriangle ht)
  refine (hsum.congr_of_eventuallyEq hev).congr_deriv ?_
  have hsin2 : 0 < Real.sin (-Real.pi * p.2) := Real.sin_pos_of_pos_of_lt_pi ha2.1 ha2.2
  have hsin3 : 0 < Real.sin (Real.pi * (p.1 + p.2)) := Real.sin_pos_of_pos_of_lt_pi ha3.1 ha3.2
  rw [Real.log_mul two_ne_zero hsin2.ne', Real.log_mul two_ne_zero hsin3.ne',
    Real.log_div hsin2.ne' hsin3.ne']
  field_simp [hpi.ne']
  ring

/-! ### 4. Kenyon–Okounkov Complex Slope, Characteristic Map, and Complex Burgers -/

/-- **Kenyon–Okounkov complex slope** `f_KO(s, t)` sending a liquid gradient `(s, t) ∈ 𝒯` to the
unique complex number in the open lower half-plane `{z : ℂ | z.im < 0}` with
`arg f = -π s` and `arg(f + 1) = π t`. -/
noncomputable def complexSlopeOfGradient (p : ℝ × ℝ) : ℂ :=
  ((Real.sin (-Real.pi * p.2) / Real.sin (Real.pi * (p.1 + p.2)) : ℝ) : ℂ) *
    (Complex.cos ((-Real.pi * p.1 : ℝ) : ℂ) +
      Complex.sin ((-Real.pi * p.1 : ℝ) : ℂ) * Complex.I)

theorem complexSlopeOfGradient_def (p : ℝ × ℝ) :
    complexSlopeOfGradient p =
      ((Real.sin (-Real.pi * p.2) / Real.sin (Real.pi * (p.1 + p.2)) : ℝ) : ℂ) *
        (Complex.cos ((-Real.pi * p.1 : ℝ) : ℂ) +
          Complex.sin ((-Real.pi * p.1 : ℝ) : ℂ) * Complex.I) := rfl

/-- Shifted polar factorization of `complexSlopeOfGradient p + 1` on `liquidSlopeTriangle`. -/
theorem complexSlopeOfGradient_add_one {p : ℝ × ℝ} (hp : p ∈ liquidSlopeTriangle) :
    complexSlopeOfGradient p + 1 =
      ((Real.sin (Real.pi * (1 - p.1)) / Real.sin (Real.pi * (p.1 + p.2)) : ℝ) : ℂ) *
        (Complex.cos ((Real.pi * p.2 : ℝ) : ℂ) +
          Complex.sin ((Real.pi * p.2 : ℝ) : ℂ) * Complex.I) := by
  rcases hp with ⟨_, _, _, _, hst⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha3 : Real.pi * (p.1 + p.2) ∈ Ioo 0 Real.pi := ⟨by nlinarith, by nlinarith⟩
  have hden : Real.sin (Real.pi * (p.1 + p.2)) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi ha3.1 ha3.2).ne'
  have hre : Real.sin (-Real.pi * p.2) * Real.cos (-Real.pi * p.1) +
      Real.sin (Real.pi * (p.1 + p.2)) =
      Real.sin (Real.pi * (1 - p.1)) * Real.cos (Real.pi * p.2) := by
    have h1 : Real.pi * (1 - p.1) = Real.pi - Real.pi * p.1 := by ring
    have h2 : Real.pi * (p.1 + p.2) = Real.pi * p.1 + Real.pi * p.2 := by ring
    have h3 : -Real.pi * p.2 = -(Real.pi * p.2) := by ring
    have h4 : -Real.pi * p.1 = -(Real.pi * p.1) := by ring
    rw [h1, Real.sin_pi_sub, h2, Real.sin_add, h3, h4, Real.sin_neg, Real.cos_neg]
    ring
  have him : Real.sin (-Real.pi * p.2) * Real.sin (-Real.pi * p.1) =
      Real.sin (Real.pi * (1 - p.1)) * Real.sin (Real.pi * p.2) := by
    have h1 : Real.pi * (1 - p.1) = Real.pi - Real.pi * p.1 := by ring
    have h3 : -Real.pi * p.2 = -(Real.pi * p.2) := by ring
    have h4 : -Real.pi * p.1 = -(Real.pi * p.1) := by ring
    rw [h1, Real.sin_pi_sub, h3, h4, Real.sin_neg, Real.sin_neg]
    ring
  rw [complexSlopeOfGradient_def, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    field_simp [hden]
    rw [show -(Real.pi * p.2) = -Real.pi * p.2 by ring,
      show -(Real.pi * p.1) = -Real.pi * p.1 by ring]
    linear_combination hre
  · simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_mul, add_zero]
    field_simp [hden]
    rw [show -(Real.pi * p.2) = -Real.pi * p.2 by ring,
      show -(Real.pi * p.1) = -Real.pi * p.1 by ring]
    linear_combination him

private lemma sin_radii_pos_of_mem_liquidSlopeTriangle {p : ℝ × ℝ}
    (hp : p ∈ liquidSlopeTriangle) :
    0 < Real.sin (-Real.pi * p.2) / Real.sin (Real.pi * (p.1 + p.2)) ∧
      0 < Real.sin (Real.pi * (1 - p.1)) / Real.sin (Real.pi * (p.1 + p.2)) := by
  rcases hp with ⟨hs0, hs1, ht1, ht0, hst⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden : 0 < Real.sin (Real.pi * (p.1 + p.2)) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)
  exact ⟨div_pos (Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)) hden,
    div_pos (Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)) hden⟩

/-- For every `p ∈ liquidSlopeTriangle`, both `complexSlopeOfGradient p` and
`complexSlopeOfGradient p + 1` lie in the open lower half-plane `{z : ℂ | z.im < 0}` (and hence in
`Complex.slitPlane`). -/
theorem complexSlopeOfGradient_im_neg {p : ℝ × ℝ} (hp : p ∈ liquidSlopeTriangle) :
    (complexSlopeOfGradient p).im < 0 ∧ (complexSlopeOfGradient p + 1).im < 0 := by
  have h1 := complexSlopeOfGradient_add_one hp
  obtain ⟨hr0, hr1⟩ := sin_radii_pos_of_mem_liquidSlopeTriangle hp
  rcases hp with ⟨hs0, hs1, ht1, ht0, _⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin_s : Real.sin (-Real.pi * p.1) < 0 := by
    rw [show -Real.pi * p.1 = -(Real.pi * p.1) by ring, Real.sin_neg]
    exact neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith))
  have hsin_t : Real.sin (Real.pi * p.2) < 0 := by
    rw [show Real.pi * p.2 = -(-Real.pi * p.2) by ring, Real.sin_neg]
    exact neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith))
  refine ⟨?_, ?_⟩
  · rw [complexSlopeOfGradient_def, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_mul, zero_add]
    exact mul_neg_of_pos_of_neg hr0 hsin_s
  · rw [h1, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_mul, zero_add]
    exact mul_neg_of_pos_of_neg hr1 hsin_t

/-- Argument characterization of `complexSlopeOfGradient` on `liquidSlopeTriangle`:
`arg(f_KO(s, t)) = -π s` and `arg(f_KO(s, t) + 1) = π t`. -/
theorem arg_complexSlopeOfGradient_and_add_one {p : ℝ × ℝ} (hp : p ∈ liquidSlopeTriangle) :
    Complex.arg (complexSlopeOfGradient p) = -Real.pi * p.1 ∧
      Complex.arg (complexSlopeOfGradient p + 1) = Real.pi * p.2 := by
  have hadd := complexSlopeOfGradient_add_one hp
  obtain ⟨hr0, hr1⟩ := sin_radii_pos_of_mem_liquidSlopeTriangle hp
  rcases hp with ⟨hs0, hs1, ht1, ht0, _⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨?_, ?_⟩
  · rw [complexSlopeOfGradient_def]
    exact Complex.arg_mul_cos_add_sin_mul_I hr0
      ⟨by nlinarith, (by nlinarith : -Real.pi * p.1 < Real.pi).le⟩
  · rw [hadd]
    exact Complex.arg_mul_cos_add_sin_mul_I hr1
      ⟨by nlinarith, (by nlinarith : Real.pi * p.2 < Real.pi).le⟩

/-- Exact norms and surface-tension gradient bridge on `liquidSlopeTriangle`:
`log ‖f_KO(p) + 1‖ = ∂₁σ(p)` and `log ‖f_KO(p)‖ = ∂₂σ(p)`. -/
theorem log_norm_complexSlopeOfGradient_eq_deriv {p : ℝ × ℝ} (hp : p ∈ liquidSlopeTriangle) :
    Real.log ‖complexSlopeOfGradient p + 1‖ =
      deriv (fun s ↦ lozengeSurfaceTension (s, p.2)) p.1 ∧
      Real.log ‖complexSlopeOfGradient p‖ =
        deriv (fun t ↦ lozengeSurfaceTension (p.1, t)) p.2 := by
  have hd1 := (hasDerivAt_lozengeSurfaceTension_fst hp).deriv
  have hd2 := (hasDerivAt_lozengeSurfaceTension_snd hp).deriv
  have hadd := complexSlopeOfGradient_add_one hp
  obtain ⟨hr0, hr1⟩ := sin_radii_pos_of_mem_liquidSlopeTriangle hp
  refine ⟨?_, ?_⟩
  · rw [hd1, hadd, norm_mul, Complex.norm_of_nonneg hr1.le,
      Complex.norm_cos_add_sin_mul_I (Real.pi * p.2), mul_one]
  · rw [hd2, complexSlopeOfGradient_def, norm_mul, Complex.norm_of_nonneg hr0.le,
      Complex.norm_cos_add_sin_mul_I (-Real.pi * p.1), mul_one]

/-- Principal complex logarithm formulas on `liquidSlopeTriangle`:
`Complex.log (f_KO p) = ∂₂σ(p) - i π p.1` and `Complex.log (f_KO p + 1) = ∂₁σ(p) + i π p.2`. -/
theorem complex_log_complexSlopeOfGradient {p : ℝ × ℝ} (hp : p ∈ liquidSlopeTriangle) :
    Complex.log (complexSlopeOfGradient p) =
      ((deriv (fun t ↦ lozengeSurfaceTension (p.1, t)) p.2 : ℝ) : ℂ) -
        Complex.I * Real.pi * (p.1 : ℂ) ∧
    Complex.log (complexSlopeOfGradient p + 1) =
      ((deriv (fun s ↦ lozengeSurfaceTension (s, p.2)) p.1 : ℝ) : ℂ) +
        Complex.I * Real.pi * (p.2 : ℂ) := by
  obtain ⟨ha0, ha1⟩ := arg_complexSlopeOfGradient_and_add_one hp
  obtain ⟨hn1, hn0⟩ := log_norm_complexSlopeOfGradient_eq_deriv hp
  refine ⟨?_, ?_⟩
  · apply Complex.ext
    · simp [Complex.log_re, hn0]
    · simp [Complex.log_im, ha0]
  · apply Complex.ext
    · simp [Complex.log_re, hn1]
    · simp [Complex.log_im, ha1]

/-- Characteristic coordinate `χ_f(x, s) = x - s * (f(x, s) / (f(x, s) + 1))`. -/
noncomputable def characteristicCoord (f : (ℝ × ℝ) → ℂ) (u : ℝ × ℝ) : ℂ :=
  (u.1 : ℂ) - (u.2 : ℂ) * (f u / (f u + 1))

/-- **Kenyon–Okounkov characteristic map**
`Ψ_f(x, s) = (f(x, s), x - s * (f(x, s) / (f(x, s) + 1))) : ℝ × ℝ → ℂ × ℂ`. -/
noncomputable def characteristicMap (f : (ℝ × ℝ) → ℂ) (u : ℝ × ℝ) : ℂ × ℂ :=
  (f u, characteristicCoord f u)

@[simp, grind =]
theorem characteristicMap_fst (f : (ℝ × ℝ) → ℂ) (u : ℝ × ℝ) :
    (characteristicMap f u).1 = f u := rfl

@[simp, grind =]
theorem characteristicMap_snd (f : (ℝ × ℝ) → ℂ) (u : ℝ × ℝ) :
    (characteristicMap f u).2 = (u.1 : ℂ) - (u.2 : ℂ) * (f u / (f u + 1)) := rfl

/-- **Global injectivity of `characteristicMap` on the liquid region**: on any subset
`L ⊆ ℝ × ℝ` where `(f u).im < 0`, `characteristicMap f` is injective on `L`. -/
theorem characteristicMap_injOn {f : (ℝ × ℝ) → ℂ} {L : Set (ℝ × ℝ)}
    (him : ∀ u ∈ L, (f u).im < 0) : Set.InjOn (characteristicMap f) L := by
  rintro ⟨x₁, s₁⟩ hu₁ ⟨x₂, s₂⟩ hu₂ heq
  have hf : f (x₁, s₁) = f (x₂, s₂) := congrArg Prod.fst heq
  have hchi : characteristicCoord f (x₁, s₁) = characteristicCoord f (x₂, s₂) :=
    congrArg Prod.snd heq
  set w : ℂ := f (x₁, s₁)
  have hw_im : w.im < 0 := him (x₁, s₁) hu₁
  have hw1_ne : w + 1 ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.one_im, add_zero, Complex.zero_im] at this
    linarith
  have hnsq : 0 < Complex.normSq (w + 1) := Complex.normSq_pos.mpr hw1_ne
  have hdiv_im : (w / (w + 1)).im = w.im / Complex.normSq (w + 1) := by
    rw [Complex.div_im]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
    ring
  have hdiv_neg : (w / (w + 1)).im < 0 := by
    rw [hdiv_im]
    exact div_neg_of_neg_of_pos hw_im hnsq
  unfold characteristicCoord at hchi
  dsimp only at hchi
  rw [← hf] at hchi
  have him_eq := congrArg Complex.im hchi
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_sub,
    zero_mul, add_zero, neg_inj] at him_eq
  have hs : s₁ = s₂ := mul_right_cancel₀ hdiv_neg.ne him_eq
  subst hs
  have hx : (x₁ : ℂ) = (x₂ : ℂ) := sub_left_inj.mp hchi
  exact Prod.ext (Complex.ofReal_injective hx) rfl

/-- Predicate stating that `f : ℝ × ℝ → ℂ` satisfies the **complex Burgers equation**
`∂_s f + ∂_x f * (f / (f + 1)) = 0` with `Im f < 0` on `L ⊆ ℝ × ℝ`. -/
def HasComplexBurgers (f : (ℝ × ℝ) → ℂ) (L : Set (ℝ × ℝ)) : Prop :=
  ∀ u ∈ L, (f u).im < 0 ∧ DifferentiableAt ℝ f u ∧
    fderiv ℝ f u (0, 1) + fderiv ℝ f u (1, 0) * (f u / (f u + 1)) = 0

@[simp, grind =]
theorem hasComplexBurgers_iff {f : (ℝ × ℝ) → ℂ} {L : Set (ℝ × ℝ)} :
    HasComplexBurgers f L ↔
      ∀ u ∈ L, (f u).im < 0 ∧ DifferentiableAt ℝ f u ∧
        fderiv ℝ f u (0, 1) + fderiv ℝ f u (1, 0) * (f u / (f u + 1)) = 0 := Iff.rfl

/-- **Equivalence between the Euler–Lagrange + curl-free PDE system and the complex Burgers
equation**: for any slope field `p : ℝ × ℝ → ℝ × ℝ` differentiable at `u` with
`p u ∈ liquidSlopeTriangle` and `f := complexSlopeOfGradient ∘ p`, `f` is differentiable at `u` and
satisfies `∂_s f(u) + ∂_x f(u) * (f(u) / (f(u) + 1)) = 0` if and only if
`∂_x(∂₁σ(p(u))) + ∂_s(∂₂σ(p(u))) = 0` and `∂_s p₁(u) = ∂_x p₂(u)`. -/
theorem hasComplexBurgers_iff_eulerLagrange {p : (ℝ × ℝ) → ℝ × ℝ} {u : ℝ × ℝ}
    (hp_mem : p u ∈ liquidSlopeTriangle) (hp_diff : DifferentiableAt ℝ p u) :
    let f : (ℝ × ℝ) → ℂ := complexSlopeOfGradient ∘ p
    let g₁ : (ℝ × ℝ) → ℝ := fun v ↦
      Real.log (Real.sin (Real.pi * (1 - (p v).1)) / Real.sin (Real.pi * ((p v).1 + (p v).2)))
    let g₂ : (ℝ × ℝ) → ℝ := fun v ↦
      Real.log (Real.sin (-Real.pi * (p v).2) / Real.sin (Real.pi * ((p v).1 + (p v).2)))
    DifferentiableAt ℝ f u ∧
      (fderiv ℝ f u (0, 1) + fderiv ℝ f u (1, 0) * (f u / (f u + 1)) = 0 ↔
        fderiv ℝ g₁ u (1, 0) + fderiv ℝ g₂ u (0, 1) = 0 ∧
          fderiv ℝ (Prod.fst ∘ p) u (0, 1) = fderiv ℝ (Prod.snd ∘ p) u (1, 0)) := by
  intro f g₁ g₂
  have hp1_diff : DifferentiableAt ℝ (Prod.fst ∘ p) u :=
    differentiable_fst.differentiableAt.comp u hp_diff
  have hp2_diff : DifferentiableAt ℝ (Prod.snd ∘ p) u :=
    differentiable_snd.differentiableAt.comp u hp_diff
  rcases hp_mem with ⟨hs0, hs1, ht1, ht0, hst⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin1_pos : 0 < Real.sin (Real.pi * (1 - (p u).1)) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)
  have hsin2_pos : 0 < Real.sin (-Real.pi * (p u).2) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)
  have hsin3_pos : 0 < Real.sin (Real.pi * ((p u).1 + (p u).2)) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)
  have hg₁_diff : DifferentiableAt ℝ g₁ u := by
    have hn : DifferentiableAt ℝ (fun v ↦ Real.sin (Real.pi * (1 - (p v).1))) u :=
      Real.differentiable_sin.differentiableAt.comp u
        ((differentiableAt_const (1 : ℝ) |>.sub hp1_diff).const_mul Real.pi)
    have hd : DifferentiableAt ℝ (fun v ↦ Real.sin (Real.pi * ((p v).1 + (p v).2))) u :=
      Real.differentiable_sin.differentiableAt.comp u
        ((hp1_diff.add hp2_diff).const_mul Real.pi)
    have hq : DifferentiableAt ℝ
        (fun v ↦ Real.sin (Real.pi * (1 - (p v).1)) /
          Real.sin (Real.pi * ((p v).1 + (p v).2))) u := by
      rw [show (fun v ↦ Real.sin (Real.pi * (1 - (p v).1)) /
          Real.sin (Real.pi * ((p v).1 + (p v).2))) =
          (fun v ↦ Real.sin (Real.pi * (1 - (p v).1))) *
            (fun v ↦ Real.sin (Real.pi * ((p v).1 + (p v).2)))⁻¹ from
        funext fun _ ↦ div_eq_mul_inv _ _]
      exact hn.mul (hd.inv hsin3_pos.ne')
    exact (Real.hasDerivAt_log (div_pos hsin1_pos hsin3_pos).ne').differentiableAt.comp u hq
  have hg₂_diff : DifferentiableAt ℝ g₂ u := by
    have hn : DifferentiableAt ℝ (fun v ↦ Real.sin (-Real.pi * (p v).2)) u :=
      Real.differentiable_sin.differentiableAt.comp u (hp2_diff.const_mul (-Real.pi))
    have hd : DifferentiableAt ℝ (fun v ↦ Real.sin (Real.pi * ((p v).1 + (p v).2))) u :=
      Real.differentiable_sin.differentiableAt.comp u
        ((hp1_diff.add hp2_diff).const_mul Real.pi)
    have hq : DifferentiableAt ℝ
        (fun v ↦ Real.sin (-Real.pi * (p v).2) /
          Real.sin (Real.pi * ((p v).1 + (p v).2))) u := by
      rw [show (fun v ↦ Real.sin (-Real.pi * (p v).2) /
          Real.sin (Real.pi * ((p v).1 + (p v).2))) =
          (fun v ↦ Real.sin (-Real.pi * (p v).2)) *
            (fun v ↦ Real.sin (Real.pi * ((p v).1 + (p v).2)))⁻¹ from
        funext fun _ ↦ div_eq_mul_inv _ _]
      exact hn.mul (hd.inv hsin3_pos.ne')
    exact (Real.hasDerivAt_log (div_pos hsin2_pos hsin3_pos).ne').differentiableAt.comp u hq
  let L₀ : (ℝ × ℝ) → ℂ := fun v ↦ (g₂ v : ℂ) - Complex.I * Real.pi * ((p v).1 : ℂ)
  let L₁ : (ℝ × ℝ) → ℂ := fun v ↦ (g₁ v : ℂ) + Complex.I * Real.pi * ((p v).2 : ℂ)
  have hL₀_fderiv : HasFDerivAt L₀
      ((Complex.ofRealCLM.comp (fderiv ℝ g₂ u)) -
        (Complex.I * Real.pi) • (Complex.ofRealCLM.comp (fderiv ℝ (Prod.fst ∘ p) u))) u :=
    (Complex.ofRealCLM.hasFDerivAt.comp u hg₂_diff.hasFDerivAt).sub
      ((Complex.ofRealCLM.hasFDerivAt.comp u hp1_diff.hasFDerivAt).const_smul
        (Complex.I * Real.pi))
  have hL₁_fderiv : HasFDerivAt L₁
      ((Complex.ofRealCLM.comp (fderiv ℝ g₁ u)) +
        (Complex.I * Real.pi) • (Complex.ofRealCLM.comp (fderiv ℝ (Prod.snd ∘ p) u))) u :=
    (Complex.ofRealCLM.hasFDerivAt.comp u hg₁_diff.hasFDerivAt).add
      ((Complex.ofRealCLM.hasFDerivAt.comp u hp2_diff.hasFDerivAt).const_smul
        (Complex.I * Real.pi))
  have hnhd : {v : ℝ × ℝ | p v ∈ liquidSlopeTriangle} ∈ 𝓝 u :=
    (isOpen_liquidSlopeTriangle.mem_nhds ⟨hs0, hs1, ht1, ht0, hst⟩) |> hp_diff.continuousAt
  have hf_ev_exp : f =ᶠ[𝓝 u] fun v ↦ Complex.exp (L₀ v) := by
    filter_upwards [hnhd] with v hv
    have him := (complexSlopeOfGradient_im_neg hv).1
    have hf_ne : f v ≠ 0 := fun h0 ↦ by
      change (f v).im < 0 at him
      simp [h0] at him
    have hlog := (complex_log_complexSlopeOfGradient hv).1
    have hd2 := (hasDerivAt_lozengeSurfaceTension_snd hv).deriv
    rw [hd2] at hlog
    change f v = Complex.exp (L₀ v)
    rw [show L₀ v = Complex.log (f v) from hlog.symm, Complex.exp_log hf_ne]
  have hf1_ev_exp : (fun v ↦ f v + 1) =ᶠ[𝓝 u] fun v ↦ Complex.exp (L₁ v) := by
    filter_upwards [hnhd] with v hv
    have him := (complexSlopeOfGradient_im_neg hv).2
    have hf1_ne : f v + 1 ≠ 0 := fun h0 ↦ by
      change (f v + 1).im < 0 at him
      simp [h0] at him
    have hlog := (complex_log_complexSlopeOfGradient hv).2
    have hd1 := (hasDerivAt_lozengeSurfaceTension_fst hv).deriv
    rw [hd1] at hlog
    rw [show L₁ v = Complex.log (f v + 1) from hlog.symm, Complex.exp_log hf1_ne]
  have hf_hasFDeriv : HasFDerivAt f
      ((Complex.exp (L₀ u)) • (fderiv ℝ L₀ u)) u := by
    have hexp : HasFDerivAt (fun v ↦ Complex.exp (L₀ v))
        ((Complex.exp (L₀ u)) • (fderiv ℝ L₀ u)) u :=
      Complex.hasDerivAt_exp (L₀ u) |>.comp_hasFDerivAt u hL₀_fderiv.differentiableAt.hasFDerivAt
    exact hexp.congr_of_eventuallyEq hf_ev_exp
  have hf1_hasFDeriv : HasFDerivAt (fun v ↦ f v + 1)
      ((Complex.exp (L₁ u)) • (fderiv ℝ L₁ u)) u := by
    have hexp : HasFDerivAt (fun v ↦ Complex.exp (L₁ v))
        ((Complex.exp (L₁ u)) • (fderiv ℝ L₁ u)) u :=
      Complex.hasDerivAt_exp (L₁ u) |>.comp_hasFDerivAt u hL₁_fderiv.differentiableAt.hasFDerivAt
    exact hexp.congr_of_eventuallyEq hf1_ev_exp
  have hf_eq_exp0 : f u = Complex.exp (L₀ u) := hf_ev_exp.eq_of_nhds
  have hf1_eq_exp1 : f u + 1 = Complex.exp (L₁ u) := hf1_ev_exp.eq_of_nhds
  have hf_diff : DifferentiableAt ℝ f u := hf_hasFDeriv.differentiableAt
  refine ⟨hf_diff, ?_⟩
  have hdf_s : fderiv ℝ f u (0, 1) = f u * fderiv ℝ L₀ u (0, 1) := by
    rw [hf_hasFDeriv.fderiv, smul_apply, smul_eq_mul, hf_eq_exp0]
  have hdf_x : fderiv ℝ f u (1, 0) = (f u + 1) * fderiv ℝ L₁ u (1, 0) := by
    have hadd_fd : fderiv ℝ (fun v ↦ f v + 1) u = fderiv ℝ f u :=
      (hf_diff.hasFDerivAt.add_const (1 : ℂ)).fderiv
    rw [← hadd_fd, hf1_hasFDeriv.fderiv, smul_apply, smul_eq_mul, hf1_eq_exp1]
  have him_u := complexSlopeOfGradient_im_neg ⟨hs0, hs1, ht1, ht0, hst⟩
  have hf_ne : f u ≠ 0 := fun h0 ↦ by
    have h1 := him_u.1
    change (f u).im < 0 at h1
    simp [h0] at h1
  have hf1_ne : f u + 1 ≠ 0 := fun h0 ↦ by
    have h2 := him_u.2
    change (f u + 1).im < 0 at h2
    simp [h0] at h2
  have hburg : fderiv ℝ f u (0, 1) + fderiv ℝ f u (1, 0) * (f u / (f u + 1)) =
      f u * (fderiv ℝ L₀ u (0, 1) + fderiv ℝ L₁ u (1, 0)) := by
    rw [hdf_s, hdf_x]
    field_simp [hf1_ne]
  have hL₀_s : fderiv ℝ L₀ u (0, 1) =
      (fderiv ℝ g₂ u (0, 1) : ℂ) -
        Complex.I * Real.pi * (fderiv ℝ (Prod.fst ∘ p) u (0, 1) : ℂ) := by
    rw [hL₀_fderiv.fderiv]
    simp [ContinuousLinearMap.comp_apply, smul_eq_mul]
  have hL₁_x : fderiv ℝ L₁ u (1, 0) =
      (fderiv ℝ g₁ u (1, 0) : ℂ) +
        Complex.I * Real.pi * (fderiv ℝ (Prod.snd ∘ p) u (1, 0) : ℂ) := by
    rw [hL₁_fderiv.fderiv]
    simp [ContinuousLinearMap.comp_apply, smul_eq_mul]
  rw [hburg, mul_eq_zero, or_iff_right hf_ne, hL₀_s, hL₁_x]
  have hre_im :
      ((fderiv ℝ g₂ u (0, 1) : ℂ) - Complex.I * Real.pi * (fderiv ℝ (Prod.fst ∘ p) u (0, 1) : ℂ) +
        ((fderiv ℝ g₁ u (1, 0) : ℂ) +
          Complex.I * Real.pi * (fderiv ℝ (Prod.snd ∘ p) u (1, 0) : ℂ)) = 0) ↔
      fderiv ℝ g₁ u (1, 0) + fderiv ℝ g₂ u (0, 1) = 0 ∧
        fderiv ℝ (Prod.fst ∘ p) u (0, 1) = fderiv ℝ (Prod.snd ∘ p) u (1, 0) := by
    rw [Complex.ext_iff]
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, Complex.zero_re, Complex.add_im, Complex.sub_im,
      Complex.mul_im, Complex.zero_im, zero_mul, mul_zero, sub_zero, zero_add, one_mul]
    constructor
    · rintro ⟨hr, hi⟩
      refine ⟨by linarith, ?_⟩
      have hsub : Real.pi * (fderiv ℝ (Prod.snd ∘ p) u (1, 0) -
          fderiv ℝ (Prod.fst ∘ p) u (0, 1)) = 0 := by linarith
      have := (mul_eq_zero.mp hsub).resolve_left hpi.ne'
      linarith
    · rintro ⟨hr, hi⟩
      exact ⟨by linarith, by rw [hi]; ring⟩
  exact hre_im

/-- **Kenyon–Okounkov Gaussian Free Field Fluctuation Conjecture** (open problem for general
simply connected domains with multiple liquid components or non-polygonal curved boundaries):
given centered rescaled random tiling height pairings `(⟨H_n^∘, φ_1⟩, ..., ⟨H_n^∘, φ_k⟩)` against
smooth compactly supported test functions `φ_j` on `L`, their `π ^ (k / 2)`-rescaled joint moments
converge to the Isserlis–Wick covariance moments of the Dirichlet Gaussian free field on `L` in the
conformal structure induced by `complexSlopeOfGradient`. -/
def KenyonOkounkovGFFConjecture {ι : Type*} (l : Filter ι)
    {Ω : ι → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : (n : ι) → Measure (Ω n))
    (pairing : (n : ι) → ((ℝ × ℝ) → ℝ) → Ω n → ℝ)
    (cov : ((ℝ × ℝ) → ℝ) → ((ℝ × ℝ) → ℝ) → ℝ)
    (testClass : Set ((ℝ × ℝ) → ℝ)) : Prop :=
  ∀ (k : ℕ) (_ : 1 ≤ k) (φ : Fin k → (ℝ × ℝ) → ℝ), (∀ j, φ j ∈ testClass) →
    Tendsto (fun n ↦ Real.pi ^ ((k : ℝ) / 2) * ∫ ω, (∏ j : Fin k, pairing n (φ j) ω) ∂(μ n)) l
      (𝓝 (∑ P ∈ Finset.univ.filter
            (fun P : Finpartition (Finset.univ : Finset (Fin k)) ↦ P.IsPairing),
          ∏ B ∈ P.parts, ProbabilityTheory.pairBlockWeight (fun a b ↦ cov (φ a) (φ b)) B))

@[simp, grind =]
theorem kenyonOkounkovGFFConjecture_iff {ι : Type*} {l : Filter ι}
    {Ω : ι → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : (n : ι) → Measure (Ω n)}
    {pairing : (n : ι) → ((ℝ × ℝ) → ℝ) → Ω n → ℝ}
    {cov : ((ℝ × ℝ) → ℝ) → ((ℝ × ℝ) → ℝ) → ℝ}
    {testClass : Set ((ℝ × ℝ) → ℝ)} :
    KenyonOkounkovGFFConjecture l μ pairing cov testClass ↔
      ∀ (k : ℕ) (_ : 1 ≤ k) (φ : Fin k → (ℝ × ℝ) → ℝ), (∀ j, φ j ∈ testClass) →
        Tendsto (fun n ↦ Real.pi ^ ((k : ℝ) / 2) * ∫ ω, (∏ j : Fin k, pairing n (φ j) ω) ∂(μ n)) l
          (𝓝 (∑ P ∈ Finset.univ.filter
                (fun P : Finpartition (Finset.univ : Finset (Fin k)) ↦ P.IsPairing),
              ∏ B ∈ P.parts, ProbabilityTheory.pairBlockWeight (fun a b ↦ cov (φ a) (φ b)) B)) :=
  Iff.rfl

end Combinatorics.LozengeTiling
