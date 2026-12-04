module

public import PaperLib.Geometry.Riemannian.SphereSobolev.Volume
public import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Basic
public import PaperLib.Probability.StochasticProcess.Modification
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance

import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Rectangle
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Kolmogorov–Chentsov Hölder Continuity on the Unit 2-Sphere

This module proves the Kolmogorov–Chentsov Hölder modification theorem on the unit 2-sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` via antipodal equatorial stereographic charts
mapping open caps bi-Lipschitzly into `[-2, 2] × [-2, 2]`, deduces the geodesic-metric Hölder
bound in `TauCeti.sphereDist`, establishes simultaneous `γ`-Hölder regularity (`0 < γ < β`) for
centered Gaussian random fields on `S²` with increment variance `O(d_S²(x, y)^{2 β})`, and
provides two non-degenerate Gaussian field witnesses on `S²` (`β = 1` and `β = 1 / 2`).

## Main declarations

* `MemHolder.sphereDist_bound`: chordal-to-geodesic Hölder bound in `TauCeti.sphereDist`.
* `ProbabilityTheory.sphereStereoCap`, `ProbabilityTheory.sphereChartRectToPlane`,
  `ProbabilityTheory.sphereStereoChartInv`, `ProbabilityTheory.sphereStereoChart`: open
  stereographic caps and bi-Lipschitz compact-square charts on unit 2-spheres.
* `ProbabilityTheory.IsAEKolmogorovProcess.exists_holderModification_sphere`: continuous
  `γ`-Hölder modification on `S²` for `0 < γ < (q - 2) / p` (`2 < q`), unique up to
  indistinguishability.
* `ProbabilityTheory.IsGaussianProcess.isAEKolmogorovProcess_sphere_of_var_le`,
  `ProbabilityTheory.exists_holderModification_sphere_of_isGaussianProcess`: all-order even
  Kolmogorov moment bounds and simultaneous `γ`-Hölder (`0 < γ < β`) continuous modification for
  centered Gaussian random fields on `S²`.
* `ProbabilityTheory.exists_holderModification_sphere_linearCoordinate_witness`,
  `ProbabilityTheory.exists_holderModification_sphere_sqrtInner_witness`: non-degenerate Gaussian
  random field witnesses on `S²` at `β = 1` and `β = 1 / 2`.
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Real RealInnerProductSpace Topology Nat

/-! ### Geodesic-metric Hölder bound on unit spheres -/

section GeodesicHolderBound

/-- Every `γ`-Hölder map on a unit sphere in a real inner product space satisfies the same
Hölder bound with respect to the spherical geodesic distance `TauCeti.sphereDist`. -/
theorem MemHolder.sphereDist_bound {H E : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [PseudoMetricSpace E]
    {γ : ℝ≥0} {f : sphere (0 : H) 1 → E} (hf : MemHolder γ f) :
    ∃ C : ℝ≥0, ∀ x y : sphere (0 : H) 1,
      dist (f x) (f y) ≤ (C : ℝ) * (TauCeti.sphereDist x y) ^ (γ : ℝ) :=
  let ⟨C, hC⟩ := hf
  ⟨C, fun x y ↦ hC.dist_le_of_le (by
    simpa only [Subtype.dist_eq, dist_eq_norm] using TauCeti.norm_sub_le_sphereDist x y)⟩

end GeodesicHolderBound

namespace ProbabilityTheory

/-! ### Antipodal stereographic caps and compact-square charts -/

section StereographicCharts

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The open stereographic cap `{x ∈ S(H) | ⟪x, z⟫ < 1 / 2}` avoiding the pole `z`. -/
def sphereStereoCap (z : sphere (0 : H) 1) : Set (sphere (0 : H) 1) :=
  {x : sphere (0 : H) 1 | ⟪(x : H), (z : H)⟫ < 1 / 2}

/-- Unfolded definition of `sphereStereoCap`. -/
theorem sphereStereoCap_def (z : sphere (0 : H) 1) :
    sphereStereoCap z = {x : sphere (0 : H) 1 | ⟪(x : H), (z : H)⟫ < 1 / 2} := by rfl

/-- Membership characterization of `sphereStereoCap`. -/
@[simp, grind =]
theorem mem_sphereStereoCap_iff {z x : sphere (0 : H) 1} :
    x ∈ sphereStereoCap z ↔ ⟪(x : H), (z : H)⟫ < 1 / 2 := by rfl

/-- `sphereStereoCap z` is open in the unit sphere. -/
theorem isOpen_sphereStereoCap (z : sphere (0 : H) 1) : IsOpen (sphereStereoCap z) := by
  have heq : sphereStereoCap z = Metric.openSphericalCap (-(z : H)) (-(1 / 2)) := by
    ext x
    simp only [mem_sphereStereoCap_iff, Metric.mem_openSphericalCap, inner_neg_right]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  exact heq ▸ Metric.isOpen_openSphericalCap (-(z : H)) (-(1 / 2))

/-- Two antipodal stereographic caps `sphereStereoCap z` and `sphereStereoCap (-z)` cover the
unit sphere. -/
theorem sphereStereoCap_union_neg (z : sphere (0 : H) 1) :
    sphereStereoCap z ∪ sphereStereoCap (-z) = Set.univ := by
  ext x
  simp only [mem_union, mem_sphereStereoCap_iff, coe_neg_sphere, inner_neg_right, mem_univ,
    iff_true]
  rcases lt_or_ge ⟪(x : H), (z : H)⟫ (1 / 2) with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-- Every point of `sphereStereoCap z` is distinct from the pole `z`. -/
theorem ne_pole_of_mem_sphereStereoCap {z x : sphere (0 : H) 1}
    (hx : x ∈ sphereStereoCap z) : x ≠ z := by
  rintro rfl
  have h1 : ⟪(x : H), (x : H)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x]; norm_num
  linarith [mem_sphereStereoCap_iff.mp hx]

/-- On `sphereStereoCap z`, the equatorial stereographic coordinate satisfies `‖y‖² < 3`. -/
theorem norm_sq_equatorialStereo_lt_three_of_mem_sphereStereoCap
    (n : ℕ) [Fact (Module.finrank ℝ H = n + 1)]
    {z x : sphere (0 : H) 1} (hx : x ∈ sphereStereoCap z) :
    ‖TauCeti.equatorialStereo n z x‖ ^ 2 < 3 := by
  have h1 := TauCeti.one_sub_inner_equatorialStereoInv n z (TauCeti.equatorialStereo n z x)
  rw [TauCeti.equatorialStereoInv_equatorialStereo n (ne_pole_of_mem_sphereStereoCap hx)] at h1
  have hpos : (0 : ℝ) < 1 + ‖TauCeti.equatorialStereo n z x‖ ^ 2 := by positivity
  have hgt : (1 / 2 : ℝ) < 2 / (1 + ‖TauCeti.equatorialStereo n z x‖ ^ 2) := by
    rw [← h1]; linarith [mem_sphereStereoCap_iff.mp hx]
  rw [lt_div_iff₀ hpos] at hgt; linarith

/-- Equatorial stereographic projection `TauCeti.equatorialStereo n z` is `2`-Lipschitz on the
open cap `sphereStereoCap z`. -/
theorem lipschitzOnWith_equatorialStereo_sphereStereoCap
    (n : ℕ) [Fact (Module.finrank ℝ H = n + 1)] (z : sphere (0 : H) 1) :
    LipschitzOnWith 2 (TauCeti.equatorialStereo n z) (sphereStereoCap z) := by
  refine LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_
  set y₁ := TauCeti.equatorialStereo n z x₁
  set y₂ := TauCeti.equatorialStereo n z x₂
  have hy₁ : 1 + ‖y₁‖ ^ 2 < 4 := by
    linarith [norm_sq_equatorialStereo_lt_three_of_mem_sphereStereoCap n hx₁]
  have hy₂ : 1 + ‖y₂‖ ^ 2 < 4 := by
    linarith [norm_sq_equatorialStereo_lt_three_of_mem_sphereStereoCap n hx₂]
  have hinner := TauCeti.one_sub_inner_equatorialStereoInv_equatorialStereoInv n z y₁ y₂
  rw [TauCeti.equatorialStereoInv_equatorialStereo n (ne_pole_of_mem_sphereStereoCap hx₁),
    TauCeti.equatorialStereoInv_equatorialStereo n (ne_pole_of_mem_sphereStereoCap hx₂)] at hinner
  have hden_pos : (0 : ℝ) < (1 + ‖y₁‖ ^ 2) * (1 + ‖y₂‖ ^ 2) := by positivity
  have hmul : 4 * ‖y₁ - y₂‖ ^ 2 = (1 + ‖y₁‖ ^ 2) * (1 + ‖y₂‖ ^ 2) * dist x₁ x₂ ^ 2 := by
    rw [Metric.dist_sq_unitSphere_eq x₁ x₂, hinner]; field_simp [hden_pos.ne']; ring
  have hprod_le : (1 + ‖y₁‖ ^ 2) * (1 + ‖y₂‖ ^ 2) ≤ 16 := by
    nlinarith [sq_nonneg ‖y₁‖, sq_nonneg ‖y₂‖]
  have hsq : ‖y₁ - y₂‖ ^ 2 ≤ (2 * dist x₁ x₂) ^ 2 := by nlinarith [sq_nonneg (dist x₁ x₂)]
  rw [dist_eq_norm, NNReal.coe_ofNat]
  nlinarith [norm_nonneg (y₁ - y₂), dist_nonneg (x := x₁) (y := x₂)]

/-- Canonical embedding of the compact square `[-2, 2] × [-2, 2]` into `EuclideanSpace ℝ (Fin 2)`.
-/
def sphereChartRectToPlane (u : Icc (-2 : ℝ) 2 × Icc (-2 : ℝ) 2) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![u.1.1, u.2.1]

/-- Unfolded definition of `sphereChartRectToPlane`. -/
theorem sphereChartRectToPlane_def :
    sphereChartRectToPlane = fun u ↦ WithLp.toLp 2 ![u.1.1, u.2.1] := by rfl

/-- Evaluation formula for `sphereChartRectToPlane`. -/
@[simp, grind =]
theorem sphereChartRectToPlane_apply (u : Icc (-2 : ℝ) 2 × Icc (-2 : ℝ) 2) :
    sphereChartRectToPlane u = WithLp.toLp 2 ![u.1.1, u.2.1] := by rfl

/-- `sphereChartRectToPlane` is `√2`-Lipschitz from the `Prod` max-metric to the Euclidean norm
on `EuclideanSpace ℝ (Fin 2)`. -/
theorem lipschitzWith_sphereChartRectToPlane :
    LipschitzWith (Real.sqrt 2).toNNReal sphereChartRectToPlane := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg 2), dist_eq_norm, Prod.dist_eq]
  set d := max (dist u.1 v.1) (dist u.2 v.2)
  have h1 : |u.1.1 - v.1.1| ≤ d := by
    rw [← Real.dist_eq, ← Subtype.dist_eq]; exact le_max_left _ _
  have h2 : |u.2.1 - v.2.1| ≤ d := by
    rw [← Real.dist_eq, ← Subtype.dist_eq]; exact le_max_right _ _
  have hd : 0 ≤ d := le_trans dist_nonneg (le_max_left _ _)
  have hsq : ‖sphereChartRectToPlane u - sphereChartRectToPlane v‖ ^ 2 ≤
      (Real.sqrt 2 * d) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mul_pow, Real.sq_sqrt zero_le_two]
    simp only [sphereChartRectToPlane_apply, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) h1 2, pow_le_pow_left₀ (abs_nonneg _) h2 2,
      sq_abs (u.1.1 - v.1.1), sq_abs (u.2.1 - v.2.1)]
  nlinarith [norm_nonneg (sphereChartRectToPlane u - sphereChartRectToPlane v),
    mul_nonneg (Real.sqrt_nonneg 2) hd]

/-- Inverse equatorial stereographic chart from `[-2, 2] × [-2, 2]` onto the unit 2-sphere
`Metric.sphere (0 : H) 1` (`finrank ℝ H = 3`) away from pole `z`. -/
noncomputable def sphereStereoChartInv [Fact (Module.finrank ℝ H = 2 + 1)]
    (z : sphere (0 : H) 1) (u : Icc (-2 : ℝ) 2 × Icc (-2 : ℝ) 2) : sphere (0 : H) 1 :=
  TauCeti.equatorialStereoInv 2 z (sphereChartRectToPlane u)

/-- Unfolded definition of `sphereStereoChartInv`. -/
theorem sphereStereoChartInv_def [Fact (Module.finrank ℝ H = 2 + 1)]
    (z : sphere (0 : H) 1) (u : Icc (-2 : ℝ) 2 × Icc (-2 : ℝ) 2) :
    sphereStereoChartInv z u = TauCeti.equatorialStereoInv 2 z (sphereChartRectToPlane u) := by rfl

/-- `sphereStereoChartInv z` is `(2 * √2)`-Lipschitz on `[-2, 2] × [-2, 2]`. -/
theorem lipschitzWith_sphereStereoChartInv [Fact (Module.finrank ℝ H = 2 + 1)]
    (z : sphere (0 : H) 1) :
    LipschitzWith (2 * (Real.sqrt 2).toNNReal) (sphereStereoChartInv z) :=
  (TauCeti.lipschitzWith_equatorialStereoInv 2 z).comp lipschitzWith_sphereChartRectToPlane

/-- Forward equatorial stereographic coordinate map from `sphereStereoCap z` into
`[-2, 2] × [-2, 2]` (defaulting to `(0, 0)` outside `sphereStereoCap z`). -/
noncomputable def sphereStereoChart [Fact (Module.finrank ℝ H = 2 + 1)]
    (z : sphere (0 : H) 1) (x : sphere (0 : H) 1) : Icc (-2 : ℝ) 2 × Icc (-2 : ℝ) 2 := by
  classical
  by_cases hx : x ∈ sphereStereoCap z
  · have hle (i : Fin 2) : |TauCeti.equatorialStereo 2 z x i| ≤ 2 := by
      have h1 : |TauCeti.equatorialStereo 2 z x i| ≤ ‖TauCeti.equatorialStereo 2 z x‖ :=
        PiLp.norm_apply_le (TauCeti.equatorialStereo 2 z x) i
      have h2 := norm_sq_equatorialStereo_lt_three_of_mem_sphereStereoCap 2 hx
      nlinarith [abs_nonneg (TauCeti.equatorialStereo 2 z x i),
        norm_nonneg (TauCeti.equatorialStereo 2 z x)]
    exact (⟨TauCeti.equatorialStereo 2 z x 0, abs_le.mp (hle 0)⟩,
           ⟨TauCeti.equatorialStereo 2 z x 1, abs_le.mp (hle 1)⟩)
  · exact (⟨0, by norm_num⟩, ⟨0, by norm_num⟩)

/-- On `sphereStereoCap z`, `sphereChartRectToPlane (sphereStereoChart z x)` recovers
`TauCeti.equatorialStereo 2 z x`. -/
theorem sphereChartRectToPlane_sphereStereoChart [Fact (Module.finrank ℝ H = 2 + 1)]
    {z x : sphere (0 : H) 1} (hx : x ∈ sphereStereoCap z) :
    sphereChartRectToPlane (sphereStereoChart z x) = TauCeti.equatorialStereo 2 z x := by
  ext i; fin_cases i <;> simp [sphereStereoChart, hx]

/-- On `sphereStereoCap z`, `sphereStereoChartInv z` is a left inverse to `sphereStereoChart z`.
-/
theorem sphereStereoChartInv_sphereStereoChart [Fact (Module.finrank ℝ H = 2 + 1)]
    {z x : sphere (0 : H) 1} (hx : x ∈ sphereStereoCap z) :
    sphereStereoChartInv z (sphereStereoChart z x) = x := by
  rw [sphereStereoChartInv_def, sphereChartRectToPlane_sphereStereoChart hx,
    TauCeti.equatorialStereoInv_equatorialStereo 2 (ne_pole_of_mem_sphereStereoCap hx)]

/-- `sphereStereoChart z` is `2`-Lipschitz on the open cap `sphereStereoCap z`. -/
theorem lipschitzOnWith_sphereStereoChart [Fact (Module.finrank ℝ H = 2 + 1)]
    (z : sphere (0 : H) 1) :
    LipschitzOnWith 2 (sphereStereoChart z) (sphereStereoCap z) := by
  refine LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_
  have hcoord (i : Fin 2) :
      |(sphereChartRectToPlane (sphereStereoChart z x₁) -
          sphereChartRectToPlane (sphereStereoChart z x₂)) i| ≤
        ‖TauCeti.equatorialStereo 2 z x₁ - TauCeti.equatorialStereo 2 z x₂‖ := by
    rw [sphereChartRectToPlane_sphereStereoChart hx₁, sphereChartRectToPlane_sphereStereoChart hx₂]
    exact PiLp.norm_apply_le (TauCeti.equatorialStereo 2 z x₁ - TauCeti.equatorialStereo 2 z x₂) i
  have hlip := (lipschitzOnWith_equatorialStereo_sphereStereoCap 2 z).dist_le_mul x₁ hx₁ x₂ hx₂
  rw [dist_eq_norm] at hlip
  rw [Prod.dist_eq]
  refine max_le ?_ ?_
  · have h0 := hcoord 0
    simp only [sphereChartRectToPlane_apply, PiLp.sub_apply, Matrix.cons_val_zero] at h0
    exact (show dist (sphereStereoChart z x₁).1 (sphereStereoChart z x₂).1 ≤ _ by
      simpa only [Subtype.dist_eq, Real.dist_eq] using h0).trans hlip
  · have h1 := hcoord 1
    simp only [sphereChartRectToPlane_apply, PiLp.sub_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero] at h1
    exact (show dist (sphereStereoChart z x₁).2 (sphereStereoChart z x₂).2 ≤ _ by
      simpa only [Subtype.dist_eq, Real.dist_eq] using h1).trans hlip

/-- `sphereStereoChart z` is continuous on the open cap `sphereStereoCap z`. -/
theorem continuousOn_sphereStereoChart [Fact (Module.finrank ℝ H = 2 + 1)]
    (z : sphere (0 : H) 1) :
    ContinuousOn (sphereStereoChart z) (sphereStereoCap z) :=
  (lipschitzOnWith_sphereStereoChart z).continuousOn

end StereographicCharts

/-! ### Kolmogorov–Chentsov Hölder modification theorem on `S²` -/

section SphereKolmogorov

private lemma memHolderOn_congr {T E : Type*} [PseudoEMetricSpace T] [PseudoEMetricSpace E]
    {r : ℝ≥0} {f g : T → E} {s : Set T} (hfg : EqOn f g s) (hg : MemHolderOn r g s) :
    MemHolderOn r f s :=
  let ⟨C, hC⟩ := hg
  ⟨C, fun x hx y hy ↦ by simpa only [hfg hx, hfg hy] using hC x hx y hy⟩

/-- **Kolmogorov–Chentsov Hölder Modification Theorem on the Unit 2-Sphere**:
every stochastic process `X : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Ω → E` into a
complete nonempty metric space satisfying `IsAEKolmogorovProcess X P p q M` with `2 < q` admits
a `P`-modification `Y` whose sample paths are everywhere continuous and globally `γ`-Hölder on
`S²` for every `0 < γ < (q - 2) / p`, and any modification with `P`-almost surely continuous paths
is `P`-indistinguishable from `Y`. -/
theorem IsAEKolmogorovProcess.exists_holderModification_sphere
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [MetricSpace E] [CompleteSpace E] [Nonempty E] {p q : ℝ} {M : ℝ≥0}
    {X : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Ω → E}
    (hX : IsAEKolmogorovProcess X P p q M) (hq : 2 < q) :
    ∃ Y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Ω → E,
      IsModification P X Y ∧
      (∀ ω, Continuous (Y · ω)) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < (q - 2) / p → MemHolder γ (Y · ω)) ∧
      (∀ Z : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Ω → E,
        IsModification P X Z → (∀ᵐ ω ∂P, Continuous (Z · ω)) → Z ≡ᵐ[P] Y) := by
  classical
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let z₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 2 1, by simp⟩
  let Upos := sphereStereoCap z₀; let Uneg := sphereStereoCap (-z₀)
  have hcover : Upos ∪ Uneg = Set.univ := sphereStereoCap_union_neg z₀
  have hle2 : (-2 : ℝ) ≤ 2 := by norm_num
  have hXpos := hX.comp_lipschitzWith (lipschitzWith_sphereStereoChartInv z₀)
  have hXneg := hX.comp_lipschitzWith (lipschitzWith_sphereStereoChartInv (-z₀))
  let Hpos := hXpos.holderModificationRect hle2 hle2 hq
  let Hneg := hXneg.holderModificationRect hle2 hle2 hq
  let Ypos : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Ω → E :=
    fun x ω ↦ Hpos (sphereStereoChart z₀ x) ω
  let Yneg : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Ω → E :=
    fun x ω ↦ Hneg (sphereStereoChart (-z₀) x) ω
  have hYpos_mod {x} (hx : x ∈ Upos) : X x =ᵐ[P] Ypos x := by
    simpa only [Ypos, sphereStereoChartInv_sphereStereoChart hx] using
      hXpos.isModification_holderModificationRect hle2 hle2 hq (sphereStereoChart z₀ x)
  have hYneg_mod {x} (hx : x ∈ Uneg) : X x =ᵐ[P] Yneg x := by
    simpa only [Yneg, sphereStereoChartInv_sphereStereoChart hx] using
      hXneg.isModification_holderModificationRect hle2 hle2 hq (sphereStereoChart (-z₀) x)
  have hYpos_contOn (ω : Ω) : ContinuousOn (Ypos · ω) Upos :=
    (hXpos.continuous_holderModificationRect hle2 hle2 hq ω).comp_continuousOn
      (continuousOn_sphereStereoChart z₀)
  have hYneg_contOn (ω : Ω) : ContinuousOn (Yneg · ω) Uneg :=
    (hXneg.continuous_holderModificationRect hle2 hle2 hq ω).comp_continuousOn
      (continuousOn_sphereStereoChart (-z₀))
  have hW_ind := (isModification_iff.mpr fun x : (Upos ∩ Uneg : Set _) ↦
      (hYpos_mod x.2.1).symm.trans (hYneg_mod x.2.2)).indistinguishable_of_continuous
    (Filter.Eventually.of_forall fun ω ↦ ((hYpos_contOn ω).mono inter_subset_left).domRestrict)
    (Filter.Eventually.of_forall fun ω ↦ ((hYneg_contOn ω).mono inter_subset_right).domRestrict)
  let Good : Ω → Prop := fun ω ↦ ∀ x ∈ Upos ∩ Uneg, Ypos x ω = Yneg x ω
  have hGood : ∀ᵐ ω ∂P, Good ω := by
    filter_upwards [hW_ind] with ω hω x hx; exact hω ⟨x, hx⟩
  let e₀ : E := Classical.arbitrary E
  let Y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Ω → E :=
    fun x ω ↦ if Good ω then (if x ∈ Upos then Ypos x ω else Yneg x ω) else e₀
  have hY_eqPos {ω : Ω} (hω : Good ω) : EqOn (Y · ω) (Ypos · ω) Upos := fun x hx ↦ by
    simp only [Y, ite_eq_left_iff.mpr fun h ↦ absurd hω h,
      ite_eq_left_iff.mpr fun h ↦ absurd hx h]
  have hY_eqNeg {ω : Ω} (hω : Good ω) : EqOn (Y · ω) (Yneg · ω) Uneg := fun x hx ↦ by
    simp only [Y, ite_eq_left_iff.mpr fun h ↦ absurd hω h]
    split_ifs with hxpos
    · exact hω x ⟨hxpos, hx⟩
    · rfl
  have hY_const {ω : Ω} (hω : ¬ Good ω) : (Y · ω) = fun _ ↦ e₀ := by
    ext x; simp only [Y, ite_eq_right_iff.mpr fun h ↦ absurd h hω]
  have hY_mod : IsModification P X Y := isModification_iff.mpr fun x ↦ by
    rcases (hcover.symm ▸ mem_univ x : x ∈ Upos ∪ Uneg) with hx | hx
    · filter_upwards [hYpos_mod hx, hGood] with ω hω hgood
      exact hω.trans (hY_eqPos hgood hx).symm
    · filter_upwards [hYneg_mod hx, hGood] with ω hω hgood
      exact hω.trans (hY_eqNeg hgood hx).symm
  have hY_cont (ω : Ω) : Continuous (Y · ω) := by
    by_cases hω : Good ω
    · rw [continuous_iff_continuousAt]; intro x
      rcases (hcover.symm ▸ mem_univ x : x ∈ Upos ∪ Uneg) with hx | hx
      · have hnhds := (isOpen_sphereStereoCap z₀).mem_nhds hx
        exact ((hYpos_contOn ω).continuousAt hnhds).congr
          (Filter.eventuallyEq_of_mem hnhds fun y hy ↦ (hY_eqPos hω hy).symm)
      · have hnhds := (isOpen_sphereStereoCap (-z₀)).mem_nhds hx
        exact ((hYneg_contOn ω).continuousAt hnhds).congr
          (Filter.eventuallyEq_of_mem hnhds fun y hy ↦ (hY_eqNeg hω hy).symm)
    · rw [hY_const hω]; exact continuous_const
  have hY_hold (ω : Ω) (γ : ℝ≥0) (hγ₀ : 0 < (γ : ℝ)) (hγ : (γ : ℝ) < (q - 2) / p) :
      MemHolder γ (Y · ω) := by
    by_cases hω : Good ω
    · have hloc : MemHolderLocally γ (Y · ω) := memHolderLocally_iff.mpr fun x ↦ by
        rcases (hcover.symm ▸ mem_univ x : x ∈ Upos ∪ Uneg) with hx | hx
        · obtain ⟨C, hC⟩ := hXpos.memHolder_holderModificationRect hle2 hle2 hq ω hγ₀ hγ
          exact ⟨Upos, (isOpen_sphereStereoCap z₀).mem_nhds hx,
            memHolderOn_congr (hY_eqPos hω) ⟨C * (2 : ℝ≥0) ^ (γ : ℝ), by
              simpa only [Ypos, Function.comp_def, mul_one] using
                hC.comp_holderOnWith (lipschitzOnWith_sphereStereoChart z₀).holderOnWith⟩⟩
        · obtain ⟨C, hC⟩ := hXneg.memHolder_holderModificationRect hle2 hle2 hq ω hγ₀ hγ
          exact ⟨Uneg, (isOpen_sphereStereoCap (-z₀)).mem_nhds hx,
            memHolderOn_congr (hY_eqNeg hω) ⟨C * (2 : ℝ≥0) ^ (γ : ℝ), by
              simpa only [Yneg, Function.comp_def, mul_one] using
                hC.comp_holderOnWith (lipschitzOnWith_sphereStereoChart (-z₀)).holderOnWith⟩⟩
      obtain ⟨C, hC⟩ := hloc.memHolderOn_of_isCompact
        (isCompact_iff_isCompact_univ.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
      exact ⟨C, holderOnWith_univ.mp hC⟩
    · rw [hY_const hω]; exact memHolder_const'
  exact ⟨Y, hY_mod, hY_cont, hY_hold, fun Z hZ hZc ↦
    (hZ.symm.trans hY_mod).indistinguishable_of_continuous hZc
      (Filter.Eventually.of_forall hY_cont)⟩

end SphereKolmogorov

/-! ### Centered Gaussian random fields on the unit 2-sphere -/

section GaussianSphere

/-- Every centered Gaussian random field on a unit sphere whose increment variance satisfies
`Var[X x - X y; P] ≤ K * d_S(x, y)^(2 β)` obeys the a.e. Kolmogorov moment condition of order
`(2 m, 2 m β)` for every positive integer `m`. -/
theorem IsGaussianProcess.isAEKolmogorovProcess_sphere_of_var_le
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {β K : ℝ} {X : sphere (0 : H) 1 → Ω → ℝ}
    (hG : IsGaussianProcess X P) (hmean : ∀ x, ∫ ω, X x ω ∂P = 0)
    (hβ : 0 < β) (hK : 0 ≤ K)
    (hvar : ∀ x y : sphere (0 : H) 1,
      Var[fun ω ↦ X x ω - X y ω; P] ≤ K * (TauCeti.sphereDist x y) ^ (2 * β))
    {m : ℕ} (hm : 0 < m) :
    IsAEKolmogorovProcess X P (2 * (m : ℝ)) (2 * (m : ℝ) * β)
      (((2 * m - 1 : ℕ)‼ : ℝ) * K ^ m * (Real.pi / 2) ^ (2 * (m : ℝ) * β)).toNNReal := by
  let X' : sphere (0 : H) 1 → Ω → ℝ := fun x ↦ (hG.aemeasurable x).mk (X x)
  have hX'_ae (x : sphere (0 : H) 1) : X x =ᵐ[P] X' x := (hG.aemeasurable x).ae_eq_mk
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hp_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have hq_pos : (0 : ℝ) < 2 * (m : ℝ) * β := by positivity
  set C : ℝ := ((2 * m - 1 : ℕ)‼ : ℝ) * K ^ m * (Real.pi / 2) ^ (2 * (m : ℝ) * β)
  have hC_nonneg : 0 ≤ C := by positivity
  refine ⟨X', IsKolmogorovProcess.mk_of_secondCountableTopology
    (fun x ↦ (hG.aemeasurable x).measurable_mk) (fun x y ↦ ?_) hp_pos hq_pos, hX'_ae⟩
  let Z : Ω → ℝ := fun ω ↦ X x ω - X y ω
  have hZ : HasGaussianLaw Z P := hG.hasGaussianLaw_fun_sub
  have hPZ : P[Z] = 0 := by
    rw [integral_sub (hG.hasGaussianLaw_eval x).integrable (hG.hasGaussianLaw_eval y).integrable,
      hmean x, hmean y, sub_self]
  set v : ℝ≥0 := Var[Z; P].toNNReal
  have hmap : P.map Z = gaussianReal 0 v := by simpa only [hPZ] using hZ.map_eq_gaussianReal
  have hcongr : (fun ω ↦ edist (X' x ω) (X' y ω) ^ (2 * (m : ℝ))) =ᵐ[P]
      (fun ω ↦ ENNReal.ofReal ((Z ω) ^ (2 * m))) := by
    filter_upwards [hX'_ae x, hX'_ae y] with ω hx hy
    rw [← hx, ← hy, edist_dist, Real.dist_eq,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le,
      show (2 * (m : ℝ)) = ((2 * m : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
      pow_mul, sq_abs, ← pow_mul]
  have hint_gauss : Integrable (fun u : ℝ ↦ u ^ (2 * m)) (gaussianReal 0 v) := by
    have hLp : MemLp (id : ℝ → ℝ) ((2 * m : ℕ) : ℝ≥0∞) (gaussianReal 0 v) :=
      (IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 v)).memLp (ENNReal.natCast_ne_top (2 * m))
    exact (hLp.integrable_norm_pow (by omega : 2 * m ≠ 0)).congr
      (Filter.Eventually.of_forall fun u ↦ by simp only [id_eq, Real.norm_eq_abs, pow_mul, sq_abs])
  have hmap_lint : ∫⁻ ω, ENNReal.ofReal (Z ω ^ (2 * m)) ∂P =
      ∫⁻ u, ENNReal.ofReal (u ^ (2 * m)) ∂(P.map Z) :=
    (lintegral_map' (f := fun u : ℝ ↦ ENNReal.ofReal (u ^ (2 * m)))
      (by fun_prop) hZ.aemeasurable).symm
  have hlint_eq : ∫⁻ ω, edist (X' x ω) (X' y ω) ^ (2 * (m : ℝ)) ∂P =
      ENNReal.ofReal ((v : ℝ) ^ m * ((2 * m - 1 : ℕ)‼ : ℝ)) := by
    rw [lintegral_congr_ae hcongr, hmap_lint, hmap,
      ← ofReal_integral_eq_lintegral_ofReal hint_gauss
        (Filter.Eventually.of_forall fun u ↦ by change 0 ≤ u ^ (2 * m); rw [pow_mul]; positivity)]
    simpa only [sub_zero] using congrArg ENNReal.ofReal
      (TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 v m)
  have hv_le : (v : ℝ) ≤ K * (TauCeti.sphereDist x y) ^ (2 * β) := by
    rw [Real.coe_toNNReal _ (variance_nonneg Z P)]; exact hvar x y
  have hsd_le : TauCeti.sphereDist x y ≤ (Real.pi / 2) * dist x y := by
    have h := TauCeti.two_div_pi_mul_sphereDist_le_norm_sub x y
    rw [← dist_eq_norm, ← Subtype.dist_eq] at h
    have hmul := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ Real.pi / 2 by positivity)
    have hsimp : Real.pi / 2 * (2 / Real.pi * TauCeti.sphereDist x y) = TauCeti.sphereDist x y := by
      field_simp [Real.pi_pos.ne']
    linarith
  have hpow_sd : (v : ℝ) ^ m ≤
      K ^ m * ((Real.pi / 2) ^ (2 * (m : ℝ) * β) * dist x y ^ (2 * (m : ℝ) * β)) := by
    calc (v : ℝ) ^ m
        ≤ (K * (TauCeti.sphereDist x y) ^ (2 * β)) ^ m := pow_le_pow_left₀ v.coe_nonneg hv_le m
      _ = K ^ m * (TauCeti.sphereDist x y) ^ (2 * (m : ℝ) * β) := by
          rw [mul_pow, ← Real.rpow_natCast ((TauCeti.sphereDist x y) ^ (2 * β)) m,
            ← Real.rpow_mul (TauCeti.sphereDist_nonneg x y)]; congr 2; ring
      _ ≤ K ^ m * ((Real.pi / 2) * dist x y) ^ (2 * (m : ℝ) * β) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (TauCeti.sphereDist_nonneg x y) hsd_le hq_pos.le) (pow_nonneg hK m)
      _ = _ := by rw [Real.mul_rpow (by positivity) dist_nonneg]
  have hbound : (v : ℝ) ^ m * ((2 * m - 1 : ℕ)‼ : ℝ) ≤ C * dist x y ^ (2 * (m : ℝ) * β) :=
    (mul_le_mul_of_nonneg_right hpow_sd (Nat.cast_nonneg _)).trans_eq (by simp only [C]; ring)
  rw [hlint_eq]
  refine (ENNReal.ofReal_le_ofReal hbound).trans_eq ?_
  rw [ENNReal.ofReal_mul hC_nonneg, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal C hC_nonneg,
    ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hq_pos.le, ← edist_dist]

/-- **Hölder Continuity of Centered Gaussian Random Fields on the Unit 2-Sphere**:
every centered real-valued Gaussian random field `X` on
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` satisfying
`Var[X x - X y; P] ≤ K * d_S²(x, y)^(2 β)` (`β > 0`, `K ≥ 0`) admits a single `P`-modification `Y`
whose sample paths are everywhere continuous and simultaneously `γ`-Hölder (both in the chordal
metric and with respect to `TauCeti.sphereDist`) for every `0 < γ < β`, and any modification with
`P`-almost surely continuous paths is `P`-indistinguishable from `Y`. -/
theorem exists_holderModification_sphere_of_isGaussianProcess
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {β K : ℝ} {X : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Ω → ℝ}
    (hG : IsGaussianProcess X P) (hmean : ∀ x, ∫ ω, X x ω ∂P = 0)
    (hβ : 0 < β) (hK : 0 ≤ K)
    (hvar : ∀ x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Var[fun ω ↦ X x ω - X y ω; P] ≤ K * (TauCeti.sphereDist x y) ^ (2 * β)) :
    ∃ Y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Ω → ℝ,
      IsModification P X Y ∧
      (∀ ω, Continuous (Y · ω)) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < β → MemHolder γ (Y · ω)) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < β →
        ∃ C : ℝ≥0, ∀ x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          |Y x ω - Y y ω| ≤ (C : ℝ) * (TauCeti.sphereDist x y) ^ (γ : ℝ)) ∧
      (∀ Z : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Ω → ℝ,
        IsModification P X Z → (∀ᵐ ω ∂P, Continuous (Z · ω)) → Z ≡ᵐ[P] Y) := by
  classical
  let mn : ℕ → ℕ := fun n ↦ ⌈1 / β⌉₊ + 1 + n
  have hstage (n : ℕ) :
      ∃ Yn : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Ω → ℝ,
        IsModification P X Yn ∧ (∀ ω, Continuous (Yn · ω)) ∧
        (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < β - 1 / (mn n : ℝ) →
          MemHolder γ (Yn · ω)) := by
    have hmn_pos : 0 < mn n := by simp only [mn]; omega
    have hmn_gt : 1 / β < (mn n : ℝ) := by
      have hceil := Nat.le_ceil (1 / β)
      have hcast : (⌈1 / β⌉₊ : ℝ) + 1 ≤ (mn n : ℝ) := by simp only [mn]; push_cast; linarith
      linarith
    have hq : 2 < 2 * (mn n : ℝ) * β := by linarith [(div_lt_iff₀ hβ).mp hmn_gt]
    obtain ⟨Yn, hYn_mod, hYn_cont, hYn_hold, _⟩ :=
      (hG.isAEKolmogorovProcess_sphere_of_var_le hmean hβ hK hvar
        hmn_pos).exists_holderModification_sphere hq
    refine ⟨Yn, hYn_mod, hYn_cont, fun ω γ hγ₀ hγ ↦ hYn_hold ω γ hγ₀ ?_⟩
    have hmn_ne : (mn n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hmn_pos).ne'
    rwa [show (2 * (mn n : ℝ) * β - 2) / (2 * (mn n : ℝ)) = β - 1 / (mn n : ℝ) by
      field_simp [hmn_ne]]
  choose Yn hYn_mod hYn_cont hYn_hold using hstage
  let Good : Ω → Prop := fun ω ↦ ∀ n : ℕ, ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    Yn 0 x ω = Yn n x ω
  have hGood : ∀ᵐ ω ∂P, Good ω :=
    ae_all_iff.mpr fun n ↦
      ((hYn_mod 0).symm.trans (hYn_mod n)).indistinguishable_of_continuous
        (Filter.Eventually.of_forall (hYn_cont 0)) (Filter.Eventually.of_forall (hYn_cont n))
  let Y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Ω → ℝ :=
    fun x ω ↦ if Good ω then Yn 0 x ω else 0
  have hY_mod : IsModification P X Y := isModification_iff.mpr fun x ↦ by
    filter_upwards [hYn_mod 0 x, hGood] with ω hω hgood
    simpa only [Y, ite_eq_left_iff.mpr fun h ↦ absurd hgood h] using hω
  have hY_cont (ω : Ω) : Continuous (Y · ω) := by
    by_cases hgood : Good ω
    · rw [show (Y · ω) = (Yn 0 · ω) by
        ext x; simp only [Y, ite_eq_left_iff.mpr fun h ↦ absurd hgood h]]
      exact hYn_cont 0 ω
    · rw [show (Y · ω) = fun _ ↦ 0 by
        ext x; simp only [Y, ite_eq_right_iff.mpr fun h ↦ absurd h hgood]]
      exact continuous_const
  have hY_hold (ω : Ω) (γ : ℝ≥0) (hγ₀ : 0 < (γ : ℝ)) (hγ : (γ : ℝ) < β) :
      MemHolder γ (Y · ω) := by
    by_cases hgood : Good ω
    · have hgap : 0 < β - (γ : ℝ) := sub_pos.mpr hγ
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (β - (γ : ℝ)))
      have hn_pos : (0 : ℝ) < (n : ℝ) := (div_pos zero_lt_one hgap).trans hn
      have hmn_ge : (n : ℝ) ≤ (mn n : ℝ) := by simp only [mn]; push_cast; linarith
      have hinv : 1 / (mn n : ℝ) < β - (γ : ℝ) :=
        (one_div_lt (hn_pos.trans_le hmn_ge) hgap).mpr (hn.trans_le hmn_ge)
      rw [show (Y · ω) = (Yn n · ω) by
        ext x; simp only [Y, ite_eq_left_iff.mpr fun h ↦ absurd hgood h]; exact hgood n x]
      exact hYn_hold n ω γ hγ₀ (by linarith)
    · rw [show (Y · ω) = fun _ ↦ 0 by
        ext x; simp only [Y, ite_eq_right_iff.mpr fun h ↦ absurd h hgood]]
      exact memHolder_const'
  have hY_geo (ω : Ω) (γ : ℝ≥0) (hγ₀ : 0 < (γ : ℝ)) (hγ : (γ : ℝ) < β) :
      ∃ C : ℝ≥0, ∀ x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        |Y x ω - Y y ω| ≤ (C : ℝ) * (TauCeti.sphereDist x y) ^ (γ : ℝ) := by
    obtain ⟨C, hC⟩ := (hY_hold ω γ hγ₀ hγ).sphereDist_bound
    exact ⟨C, fun x y ↦ by simpa only [Real.dist_eq] using hC x y⟩
  exact ⟨Y, hY_mod, hY_cont, hY_hold, hY_geo, fun Z hZ hZc ↦
    (hZ.symm.trans hY_mod).indistinguishable_of_continuous hZc
      (Filter.Eventually.of_forall hY_cont)⟩

end GaussianSphere

/-! ### Non-degenerate Gaussian random field witnesses on `S²` -/

section Witnesses

private lemma isGaussianProcess_mul_id_gaussianReal {T : Type*} (c : T → ℝ) :
    IsGaussianProcess (fun t (ω : ℝ) ↦ c t * ω) (gaussianReal 0 1) where
  hasGaussianLaw I := by
    let L : ℝ →L[ℝ] (I → ℝ) :=
      { toFun := fun ω t ↦ c t.1 * ω
        map_add' := fun a b ↦ by ext t; simp [mul_add]
        map_smul' := fun r a ↦ by ext t; simp; ring }
    have hcomp : (fun ω : ℝ ↦ I.restrict (fun t ↦ c t * ω)) = L ∘ id := by ext ω t; rfl
    rw [hcomp]
    exact (IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 1)).map L

private lemma variance_mul_id_gaussianReal (a : ℝ) :
    Var[fun ω : ℝ ↦ a * ω; gaussianReal 0 1] = a ^ 2 := by
  have h := variance_const_mul a (X := (id : ℝ → ℝ)) (μ := gaussianReal 0 1)
  have h1 : Var[(id : ℝ → ℝ); gaussianReal 0 1] = 1 := by
    simpa only [NNReal.coe_one] using variance_id_gaussianReal (μ := 0) (v := 1)
  simpa only [Pi.mul_apply, id_eq, h1, mul_one] using h

private lemma sq_sub_sqrt_le_abs_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤ |a - b| := by
  rcases le_total b a with hba | hab
  · have hle := Real.sqrt_le_sqrt hba
    rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg b]
  · have hle := Real.sqrt_le_sqrt hab
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a]

/-- **Linear coordinate Gaussian field witness on `S²` (`β = 1`)**: for any direction
`v : EuclideanSpace ℝ (Fin 3)`, the centered Gaussian random field `X x ω = ⟪x, v⟫ * ω` on
`(ℝ, gaussianReal 0 1)` satisfies all hypotheses of
`exists_holderModification_sphere_of_isGaussianProcess` with `β = 1` and `K = ‖v‖ ^ 2`. -/
theorem exists_holderModification_sphere_linearCoordinate_witness
    (v : EuclideanSpace ℝ (Fin 3)) :
    let X : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ → ℝ :=
      fun x ω ↦ ⟪(x : EuclideanSpace ℝ (Fin 3)), v⟫ * ω
    IsGaussianProcess X (gaussianReal 0 1) ∧
    (∀ x, ∫ ω, X x ω ∂gaussianReal 0 1 = 0) ∧
    (∀ x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Var[fun ω ↦ X x ω - X y ω; gaussianReal 0 1] ≤
        ‖v‖ ^ 2 * (TauCeti.sphereDist x y) ^ (2 * (1 : ℝ))) ∧
    (∃ Y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ → ℝ,
      IsModification (gaussianReal 0 1) X Y ∧
      (∀ ω, Continuous (Y · ω)) ∧
      (∀ (ω : ℝ) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < 1 → MemHolder γ (Y · ω))) := by
  intro X
  have hG : IsGaussianProcess X (gaussianReal 0 1) := by
    simpa only [X] using
      isGaussianProcess_mul_id_gaussianReal fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        ⟪(x : EuclideanSpace ℝ (Fin 3)), v⟫
  have hmean (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      ∫ ω, X x ω ∂gaussianReal 0 1 = 0 := by rw [integral_const_mul, integral_id_gaussianReal]; simp
  have hvar (x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      Var[fun ω ↦ X x ω - X y ω; gaussianReal 0 1] ≤
        ‖v‖ ^ 2 * (TauCeti.sphereDist x y) ^ (2 * (1 : ℝ)) := by
    have hsub : (fun ω : ℝ ↦ X x ω - X y ω) =
        fun ω ↦ ⟪(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)), v⟫ * ω := by
      ext ω; simp only [X, inner_sub_left]; ring
    rw [hsub, variance_mul_id_gaussianReal, mul_one, Real.rpow_two]
    have hprod := (abs_real_inner_le_norm
      ((x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))) v).trans
      (mul_le_mul_of_nonneg_right (TauCeti.norm_sub_le_sphereDist x y) (norm_nonneg v))
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hprod 2
    rw [sq_abs, mul_pow] at hsq; linarith
  obtain ⟨Y, hY_mod, hY_cont, hY_hold, _, _⟩ :=
    exists_holderModification_sphere_of_isGaussianProcess hG hmean zero_lt_one (sq_nonneg ‖v‖) hvar
  exact ⟨hG, hmean, hvar, ⟨Y, hY_mod, hY_cont, hY_hold⟩⟩

/-- **Fractional square-root height Gaussian field witness on `S²` (`β = 1 / 2`)**: for any unit
direction `z₀ ∈ S²`, the centered Gaussian random field `X x ω = √|⟪x, z₀⟫| * ω` on
`(ℝ, gaussianReal 0 1)` satisfies all hypotheses of
`exists_holderModification_sphere_of_isGaussianProcess` with fractional exponent `β = 1 / 2` and
constant `K = 1`, attaining unit variance at `z₀`. -/
theorem exists_holderModification_sphere_sqrtInner_witness
    (z₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    let X : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ → ℝ :=
      fun x ω ↦ Real.sqrt |⟪(x : EuclideanSpace ℝ (Fin 3)), (z₀ : EuclideanSpace ℝ (Fin 3))⟫| * ω
    IsGaussianProcess X (gaussianReal 0 1) ∧
    (∀ x, ∫ ω, X x ω ∂gaussianReal 0 1 = 0) ∧
    Var[X z₀; gaussianReal 0 1] = 1 ∧
    (∀ x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Var[fun ω ↦ X x ω - X y ω; gaussianReal 0 1] ≤
        1 * (TauCeti.sphereDist x y) ^ (2 * (1 / 2 : ℝ))) ∧
    (∃ Y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ → ℝ,
      IsModification (gaussianReal 0 1) X Y ∧
      (∀ ω, Continuous (Y · ω)) ∧
      (∀ (ω : ℝ) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < 1 / 2 → MemHolder γ (Y · ω))) := by
  intro X
  have hG : IsGaussianProcess X (gaussianReal 0 1) := by
    simpa only [X] using
      isGaussianProcess_mul_id_gaussianReal fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        Real.sqrt |⟪(x : EuclideanSpace ℝ (Fin 3)), (z₀ : EuclideanSpace ℝ (Fin 3))⟫|
  have hmean (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      ∫ ω, X x ω ∂gaussianReal 0 1 = 0 := by rw [integral_const_mul, integral_id_gaussianReal]; simp
  have hvar_pole : Var[X z₀; gaussianReal 0 1] = 1 := by
    have h1 : ⟪(z₀ : EuclideanSpace ℝ (Fin 3)), (z₀ : EuclideanSpace ℝ (Fin 3))⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere z₀]; norm_num
    change Var[fun ω : ℝ ↦ Real.sqrt
      |⟪(z₀ : EuclideanSpace ℝ (Fin 3)), (z₀ : EuclideanSpace ℝ (Fin 3))⟫| * ω;
      gaussianReal 0 1] = 1
    rw [variance_mul_id_gaussianReal, h1, abs_one, Real.sqrt_one, one_pow]
  have hvar (x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      Var[fun ω ↦ X x ω - X y ω; gaussianReal 0 1] ≤
        1 * (TauCeti.sphereDist x y) ^ (2 * (1 / 2 : ℝ)) := by
    set a := |⟪(x : EuclideanSpace ℝ (Fin 3)), (z₀ : EuclideanSpace ℝ (Fin 3))⟫|
    set b := |⟪(y : EuclideanSpace ℝ (Fin 3)), (z₀ : EuclideanSpace ℝ (Fin 3))⟫|
    have hsub : (fun ω : ℝ ↦ X x ω - X y ω) = fun ω ↦ (Real.sqrt a - Real.sqrt b) * ω := by
      ext ω; simp only [X, a, b]; ring
    rw [hsub, variance_mul_id_gaussianReal, show 2 * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
      one_mul]
    have habs : |a - b| ≤ ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ :=
      (abs_abs_sub_abs_le _ _).trans <| by
        rw [← inner_sub_left]
        simpa only [norm_eq_of_mem_sphere z₀, mul_one] using
          abs_real_inner_le_norm
            ((x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)))
            (z₀ : EuclideanSpace ℝ (Fin 3))
    exact (sq_sub_sqrt_le_abs_sub (abs_nonneg _) (abs_nonneg _)).trans
      (habs.trans (TauCeti.norm_sub_le_sphereDist x y))
  obtain ⟨Y, hY_mod, hY_cont, hY_hold, _, _⟩ :=
    exists_holderModification_sphere_of_isGaussianProcess hG hmean (by norm_num) zero_le_one hvar
  exact ⟨hG, hmean, hvar_pole, hvar, ⟨Y, hY_mod, hY_cont, hY_hold⟩⟩

end Witnesses

end ProbabilityTheory
