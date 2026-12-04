module

public import PaperLib.Analysis.QuantitativeRectifiability.Basic
public import PaperLib.Analysis.QuantitativeRectifiability.DorronsoroCubes
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.Hausdorff

import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.MeasureTheory.Function.AreaFormula.Integral
import TauCeti.MeasureTheory.Function.AreaFormula.Lipschitz

/-!
# Lipschitz Extensions, Degenerate Cubes, Orthogonal Embeddings, and Area Pullbacks

This module provides geometric and measure-theoretic scaffolding for the David–Semmes
bi-Lipschitz piece extraction and global bi-Lipschitz analysis:

* `MeasureTheory.volume_eq_scalarFactor_smul_hausdorff`,
  `MeasureTheory.hausdorffMeasure_eq_inv_scalarFactor_mul_volume`: conversion between
  Lebesgue volume and $d$-dimensional Hausdorff measure on $\mathbb{R}^d$.
* `MeasureTheory.exists_lipschitzWith_extension_of_lipschitzOnWith`: coordinatewise McShane
  extension on Euclidean spaces.
* `MeasureTheory.lipschitzCutoff`, `MeasureTheory.lipschitzCutoffMap`: radial $1$-Lipschitz cutoff
  preserving global Lipschitz control independent of the cutoff radius.
* `MeasureTheory.IsADRegularSetWith.upper_bound_closedBall_all_radius`: all-radius upper ADR
  ball bound in $\mathbb{R}^m$.
* `MeasureTheory.hausdorffMeasure_image_cube_le_of_degenerate`: Hausdorff measure bound on the
  image of a dyadic cube with a degenerate linear approximation (uniform across all $d \ge 1$).
* `MeasureTheory.euclidDyadicIdx`, `MeasureTheory.euclidDyadicCube_subset_of_lt_of_nonempty`,
  `MeasureTheory.exists_maximal_dyadic_subfamily`: dyadic nesting and maximal disjoint extraction.
* `MeasureTheory.euclidAppend`, `MeasureTheory.euclidEmbedLeft`, `MeasureTheory.euclidProjLeft`,
  `MeasureTheory.euclidProjRight`: orthogonal coordinate splitting
  $\mathbb{R}^m \oplus \mathbb{R}^d \cong \mathbb{R}^{m + d}$.
* `MeasureTheory.isADRegularSetWith_range_of_bilipschitz`,
  `MeasureTheory.ae_normDet_fderiv_bounds_of_bilipschitz`,
  `MeasureTheory.lintegral_range_bilipschitz_eq`, `MeasureTheory.integral_range_bilipschitz_eq`:
  global unbounded $d$-ADR and weighted Area-formula pullbacks on bi-Lipschitz images.
-/

@[expose] public section

open Set Filter Metric MeasureTheory Measure Module
open scoped ENNReal NNReal Topology Pointwise RealInnerProductSpace

namespace MeasureTheory

section VolumeHausdorffAndMcShane

/-- Proportionality between `volume` and `μH[d]` on `EuclideanSpace ℝ (Fin d)`. -/
theorem volume_eq_scalarFactor_smul_hausdorff (d : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) =
      addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[d] • μH[d] := by
  rw [← Measure.euclideanHausdorffMeasure_def, EuclideanSpace.euclideanHausdorffMeasure_eq_volume]

/-- Explicit scalar factor converting `volume` to `μH[d]` on `EuclideanSpace ℝ (Fin d)`. -/
theorem hausdorffMeasure_eq_inv_scalarFactor_mul_volume (d : ℕ)
    (s : Set (EuclideanSpace ℝ (Fin d))) :
    μH[d] s =
      ((addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[d] : ℝ≥0) :
        ℝ≥0∞)⁻¹ * volume s := by
  set α : ℝ≥0 := addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[d]
  have hα : (α : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero d
  have hv : volume s = (α : ℝ≥0∞) * μH[d] s := by
    have h := congr_arg (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ s)
      (volume_eq_scalarFactor_smul_hausdorff d)
    rw [smul_apply, ENNReal.smul_def, smul_eq_mul] at h
    exact h
  rw [hv, ← mul_assoc, ENNReal.inv_mul_cancel hα ENNReal.coe_ne_top, one_mul]

/-- Coordinatewise McShane extension on Euclidean spaces: any `M`-Lipschitz map on a subset
$s \subseteq \mathbb{R}^d$ into $\mathbb{R}^m$ extends to a globally $(\sqrt{m} M)$-Lipschitz
map $\mathbb{R}^d \to \mathbb{R}^m$. -/
theorem exists_lipschitzWith_extension_of_lipschitzOnWith {d m : ℕ} {M : ℝ≥0}
    {s : Set (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} (hg : LipschitzOnWith M g s) :
    ∃ G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m),
      LipschitzWith (Real.toNNReal (Real.sqrt m * (M : ℝ))) G ∧ EqOn g G s := by
  have hcoord : ∀ i : Fin m, ∃ Gᵢ : EuclideanSpace ℝ (Fin d) → ℝ,
      LipschitzWith M Gᵢ ∧ EqOn (fun u ↦ g u i) Gᵢ s := by
    intro i
    have h1 : LipschitzOnWith M (fun u ↦ g u i) s := by
      refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
      have hle := hg.dist_le_mul u hu v hv
      calc dist (g u i) (g v i)
          = |(g u - g v) i| := by rw [Real.dist_eq, PiLp.sub_apply]
        _ ≤ ‖g u - g v‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (g u - g v) i
        _ = dist (g u) (g v) := (dist_eq_norm _ _).symm
        _ ≤ (M : ℝ) * dist u v := hle
    exact h1.extend_real
  choose G_coord hG_lip hG_eq using hcoord
  refine ⟨fun u ↦ WithLp.toLp 2 (fun i ↦ G_coord i u), ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    have hnn : 0 ≤ Real.sqrt m * (M : ℝ) := by positivity
    rw [Real.coe_toNNReal _ hnn, dist_eq_norm]
    have hsq :
        ‖WithLp.toLp 2 (fun i ↦ G_coord i u) - WithLp.toLp 2 (fun i ↦ G_coord i v)‖ ^ 2 ≤
        (Real.sqrt m * (M : ℝ) * dist u v) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin m, ‖(WithLp.toLp 2 (fun j ↦ G_coord j u) -
              WithLp.toLp 2 (fun j ↦ G_coord j v)) i‖ ^ 2
          ≤ ∑ _i : Fin m, ((M : ℝ) * dist u v) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hi := (hG_lip i).dist_le_mul u v
            rw [PiLp.sub_apply, Real.norm_eq_abs]
            rw [Real.dist_eq] at hi
            exact pow_le_pow_left₀ (abs_nonneg _) hi 2
        _ = (m : ℝ) * ((M : ℝ) * dist u v) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (Real.sqrt m * (M : ℝ) * dist u v) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]; ring
    exact le_of_sq_le_sq hsq (by positivity)
  · intro u hu
    ext i
    exact hG_eq i hu

/-- Radial Lipschitz cutoff equal to $1$ on $\overline{B}(0, R)$ and $0$ outside $B(0, 2R)$. -/
noncomputable def lipschitzCutoff {d : ℕ} (R : ℝ) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  max 0 (min 1 (2 - ‖u‖ / R))

/-- Truncated Lipschitz map $\chi_R(u) (g(u) - g(0))$. -/
noncomputable def lipschitzCutoffMap {d m : ℕ} (R : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin m) :=
  lipschitzCutoff R u • (g u - g 0)

@[simp] theorem lipschitzCutoff_of_norm_le {d : ℕ} {R : ℝ} (hR : 0 < R)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ ≤ R) : lipschitzCutoff R u = 1 := by
  dsimp [lipschitzCutoff]
  have h1 : ‖u‖ / R ≤ 1 := (div_le_one hR).mpr hu
  have h2 : min (1 : ℝ) (2 - ‖u‖ / R) = 1 := min_eq_left (by linarith)
  rw [h2]; norm_num

@[simp] theorem lipschitzCutoff_of_le_norm {d : ℕ} {R : ℝ} (hR : 0 < R)
    {u : EuclideanSpace ℝ (Fin d)} (hu : 2 * R ≤ ‖u‖) : lipschitzCutoff R u = 0 := by
  dsimp [lipschitzCutoff]
  have h1 : 2 ≤ ‖u‖ / R := (le_div_iff₀ hR).mpr hu
  have h2 : min (1 : ℝ) (2 - ‖u‖ / R) ≤ 0 := (min_le_right _ _).trans (by linarith)
  exact max_eq_left h2

theorem lipschitzCutoff_nonneg {d : ℕ} (R : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    0 ≤ lipschitzCutoff R u := le_max_left _ _

theorem lipschitzCutoff_le_one {d : ℕ} (R : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    lipschitzCutoff R u ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem abs_lipschitzCutoff_sub_le {d : ℕ} {R : ℝ} (hR : 0 < R)
    (u v : EuclideanSpace ℝ (Fin d)) :
    |lipschitzCutoff R u - lipschitzCutoff R v| ≤ R⁻¹ * ‖u - v‖ := by
  have hmax : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b ↦ by
    rw [abs_le]
    have h1 := le_abs_self (a - b)
    have h2 := neg_le_abs (a - b)
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
      simp only [max_eq_right, max_eq_left, ha, hb] <;> constructor <;> linarith
  have hmin : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := fun a b ↦ by
    rw [abs_le]
    have h1 := le_abs_self (a - b)
    have h2 := neg_le_abs (a - b)
    rcases le_total a 1 with ha | ha <;> rcases le_total b 1 with hb | hb <;>
      simp only [min_eq_right, min_eq_left, ha, hb] <;> constructor <;> linarith
  calc |lipschitzCutoff R u - lipschitzCutoff R v|
      ≤ |min 1 (2 - ‖u‖ / R) - min 1 (2 - ‖v‖ / R)| := hmax _ _
    _ ≤ |(2 - ‖u‖ / R) - (2 - ‖v‖ / R)| := hmin _ _
    _ = |(‖v‖ - ‖u‖) / R| := by congr 1; ring
    _ = |‖v‖ - ‖u‖| / R := by rw [abs_div, abs_of_pos hR]
    _ ≤ ‖v - u‖ / R := div_le_div_of_nonneg_right (abs_norm_sub_norm_le v u) hR.le
    _ = R⁻¹ * ‖u - v‖ := by rw [norm_sub_rev, div_eq_inv_mul]

theorem lipschitzCutoffMap_eq_sub {d m : ℕ} {R : ℝ} (hR : 0 < R)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ ≤ R) :
    lipschitzCutoffMap R g u = g u - g 0 := by
  simp [lipschitzCutoffMap, lipschitzCutoff_of_norm_le hR hu]

theorem tsupport_lipschitzCutoffMap_subset {d m : ℕ} {R : ℝ} (hR : 0 < R)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) :
    tsupport (lipschitzCutoffMap R g) ⊆ Metric.closedBall 0 (2 * R) := by
  refine closure_minimal (fun u hu ↦ ?_) Metric.isClosed_closedBall
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  push Not at hgt
  exact hu (by simp [lipschitzCutoffMap, lipschitzCutoff_of_le_norm hR hgt.le])

theorem hasCompactSupport_lipschitzCutoffMap {d m : ℕ} {R : ℝ} (hR : 0 < R)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) :
    HasCompactSupport (lipschitzCutoffMap R g) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R))
    ((subset_tsupport _).trans (tsupport_lipschitzCutoffMap_subset hR g))

/-- The radial cutoff `lipschitzCutoffMap R g` is globally `(3 * M)`-Lipschitz, uniformly in
$R > 0$. -/
theorem lipschitzWith_lipschitzCutoffMap {d m : ℕ} {R : ℝ} (hR : 0 < R) {M : ℝ≥0}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} (hg : LipschitzWith M g) :
    LipschitzWith (3 * M) (lipschitzCutoffMap R g) := by
  have hmain : ∀ u v : EuclideanSpace ℝ (Fin d), ‖v‖ ≤ 2 * R →
      ‖lipschitzCutoffMap R g u - lipschitzCutoffMap R g v‖ ≤
        (3 * M : ℝ) * ‖u - v‖ := by
    intro u v hv
    have hsplit : lipschitzCutoffMap R g u - lipschitzCutoffMap R g v =
        lipschitzCutoff R u • (g u - g v) +
        (lipschitzCutoff R u - lipschitzCutoff R v) • (g v - g 0) := by
      simp only [lipschitzCutoffMap, smul_sub, sub_smul]; abel
    rw [hsplit]
    have h1 : ‖lipschitzCutoff R u • (g u - g v)‖ ≤ (M : ℝ) * ‖u - v‖ := by
      rw [norm_smul, Real.norm_of_nonneg (lipschitzCutoff_nonneg R u)]
      calc lipschitzCutoff R u * ‖g u - g v‖
          ≤ 1 * ((M : ℝ) * ‖u - v‖) := by
            refine mul_le_mul (lipschitzCutoff_le_one R u) ?_ (norm_nonneg _) zero_le_one
            simpa [dist_eq_norm] using hg.dist_le_mul u v
        _ = (M : ℝ) * ‖u - v‖ := one_mul _
    have h2 : ‖(lipschitzCutoff R u - lipschitzCutoff R v) • (g v - g 0)‖ ≤
        2 * (M : ℝ) * ‖u - v‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hgv : ‖g v - g 0‖ ≤ (M : ℝ) * (2 * R) := by
        have h := hg.dist_le_mul v 0
        rw [dist_eq_norm, dist_zero_right] at h
        exact h.trans (mul_le_mul_of_nonneg_left hv M.coe_nonneg)
      calc |lipschitzCutoff R u - lipschitzCutoff R v| * ‖g v - g 0‖
          ≤ (R⁻¹ * ‖u - v‖) * ((M : ℝ) * (2 * R)) :=
            mul_le_mul (abs_lipschitzCutoff_sub_le hR u v) hgv (norm_nonneg _) (by positivity)
        _ = 2 * (M : ℝ) * ‖u - v‖ * (R⁻¹ * R) := by ring
        _ = 2 * (M : ℝ) * ‖u - v‖ := by rw [inv_mul_cancel₀ hR.ne', mul_one]
    calc ‖lipschitzCutoff R u • (g u - g v) +
            (lipschitzCutoff R u - lipschitzCutoff R v) • (g v - g 0)‖
        ≤ ‖lipschitzCutoff R u • (g u - g v)‖ +
            ‖(lipschitzCutoff R u - lipschitzCutoff R v) • (g v - g 0)‖ := norm_add_le _ _
      _ ≤ (M : ℝ) * ‖u - v‖ + 2 * (M : ℝ) * ‖u - v‖ := add_le_add h1 h2
      _ = (3 * M : ℝ) * ‖u - v‖ := by ring
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_mul, NNReal.coe_ofNat]
  by_cases hv : ‖v‖ ≤ 2 * R
  · exact hmain u v hv
  · by_cases hu : ‖u‖ ≤ 2 * R
    · rw [norm_sub_rev, norm_sub_rev u v]
      exact hmain v u hu
    · push Not at hu hv
      rw [lipschitzCutoffMap, lipschitzCutoffMap, lipschitzCutoff_of_le_norm hR hu.le,
        lipschitzCutoff_of_le_norm hR hv.le, zero_smul, zero_smul, sub_self, norm_zero]
      positivity

end VolumeHausdorffAndMcShane

section UpperADRAndDegenerateCubes

/-- **All-radius upper ADR bound on $\mathbb{R}^m$.** For any $(d, C)$-ADR set
$E \subseteq \mathbb{R}^m$ ($d \ge 1$), every center $z \in \mathbb{R}^m$ and every radius $r > 0$
(even exceeding $\mathrm{diam}(E)$),
$\mathcal{H}^d(E \cap \overline{B}(z, r)) \le (2m + 1)^m \cdot C \cdot 3^d \cdot r^d$. -/
theorem IsADRegularSetWith.upper_bound_closedBall_all_radius {m d : ℕ} (hd : 1 ≤ d)
    {C : ℝ} {E : Set (EuclideanSpace ℝ (Fin m))} (hE : IsADRegularSetWith d C E)
    (z : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 < r) :
    μH[d] (E ∩ Metric.closedBall z r) ≤
      ENNReal.ofReal (((2 * m + 1 : ℕ) : ℝ) ^ m * C * (3 : ℝ) ^ d * r ^ d) := by
  have hC_pos : 0 < C := hE.pos_constant
  rcases (E ∩ Metric.closedBall z r).eq_empty_or_nonempty with hemp | ⟨y, hyE, hyB⟩
  · rw [hemp, measure_empty]; exact bot_le
  have hsub3 : E ∩ Metric.closedBall z r ⊆ E ∩ Metric.ball y (3 * r) := by
    intro w ⟨hwE, hwB⟩
    refine ⟨hwE, Metric.mem_ball.mpr ?_⟩
    have h1 : dist w z ≤ r := Metric.mem_closedBall.mp hwB
    have h2 : dist y z ≤ r := Metric.mem_closedBall.mp hyB
    linarith [dist_triangle_right w y z]
  by_cases hdiam : ENNReal.ofReal (3 * r) ≤ Metric.ediam E
  · refine (measure_mono hsub3).trans ((hE.upper_bound hyE (by positivity) hdiam).trans ?_)
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_pow]
    have h1 : (1 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) ^ m :=
      one_le_pow₀ (by exact_mod_cast Nat.succ_pos _)
    have h2 : 0 ≤ C * (3 : ℝ) ^ d * r ^ d := by positivity
    nlinarith
  · push Not at hdiam
    have htop : Metric.ediam E ≠ ⊤ := ne_top_of_lt (lt_trans hdiam ENNReal.ofReal_lt_top)
    set D : ℝ := (Metric.ediam E).toReal
    have hD_pos : 0 < D := ENNReal.toReal_pos (hE.ediam_pos hd).ne' htop
    have hD_lt : D < 3 * r := by
      have h1 := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hdiam
      rwa [ENNReal.toReal_ofReal (by positivity)] at h1
    have hD_le_ediam : ENNReal.ofReal D ≤ Metric.ediam E := by
      rw [ENNReal.ofReal_toReal htop]
    let N : ℕ := 2 * m + 1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    let cell : (Fin m → Fin N) → Set (EuclideanSpace ℝ (Fin m)) := fun a ↦
      {w ∈ E | ∀ j : Fin m,
        -D + (a j : ℝ) * (2 * D / N) ≤ w j - y j ∧
        w j - y j ≤ -D + ((a j : ℝ) + 1) * (2 * D / N)}
    have hcov : E ⊆ ⋃ a : Fin m → Fin N, cell a := by
      intro w hw
      have hw_dist : dist w y ≤ D := by
        have hed := Metric.edist_le_ediam_of_mem hw hyE
        rw [edist_dist] at hed
        have h1 := ENNReal.toReal_mono htop hed
        rwa [ENNReal.toReal_ofReal dist_nonneg] at h1
      have hcoord : ∀ j : Fin m, ∃ a : Fin N,
          -D + (a : ℝ) * (2 * D / N) ≤ w j - y j ∧
          w j - y j ≤ -D + ((a : ℝ) + 1) * (2 * D / N) := by
        intro j
        have habs : |w j - y j| ≤ D := by
          have hle := PiLp.norm_apply_le (w - y) j
          rw [PiLp.sub_apply, Real.norm_eq_abs] at hle
          exact hle.trans (by rwa [← dist_eq_norm])
        have hlo : -D ≤ w j - y j := (abs_le.mp habs).1
        have hhi : w j - y j ≤ D := (abs_le.mp habs).2
        let t : ℝ := (w j - y j + D) / (2 * D / N)
        have ht_nn : 0 ≤ t := div_nonneg (by linarith) (by positivity)
        have ht_le : t ≤ (N : ℝ) := by
          dsimp [t]
          rw [div_le_iff₀ (by positivity)]
          have hmul : (N : ℝ) * (2 * D / N) = 2 * D := by field_simp [hN_pos.ne']
          linarith
        let idx : ℕ := min (Nat.floor t) (N - 1)
        have hidx_lt : idx < N := (min_le_right _ _).trans_lt (Nat.sub_lt (by omega) one_pos)
        refine ⟨⟨idx, hidx_lt⟩, ?_, ?_⟩
        · have hidx_le : (idx : ℝ) ≤ t := by
            have h1 : (idx : ℝ) ≤ (Nat.floor t : ℝ) := by exact_mod_cast min_le_left _ _
            exact h1.trans (Nat.floor_le ht_nn)
          have h2 : (idx : ℝ) * (2 * D / N) ≤ w j - y j + D :=
            (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * D / N)).mp hidx_le
          linarith
        · by_cases hfl : Nat.floor t ≤ N - 1
          · have hidx_eq : idx = Nat.floor t := min_eq_left hfl
            have ht_lt : t < (idx : ℝ) + 1 := by
              rw [hidx_eq]; exact Nat.lt_floor_add_one t
            have h2 : w j - y j + D ≤ ((idx : ℝ) + 1) * (2 * D / N) :=
              (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * D / N)).mp ht_lt.le
            linarith
          · have hidx_eq : idx = N - 1 := min_eq_right (by omega)
            have hN_eq : ((idx : ℝ) + 1) * (2 * D / N) = 2 * D := by
              have h1 : (idx : ℝ) + 1 = (N : ℝ) := by
                rw [hidx_eq]; exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
              rw [h1]; field_simp [hN_pos.ne']
            linarith
      choose a ha using hcoord
      exact Set.mem_iUnion.mpr ⟨a, hw, ha⟩
    have hcell_le : ∀ a : Fin m → Fin N, μH[d] (cell a) ≤ ENNReal.ofReal (C * D ^ d) := by
      intro a
      rcases (cell a).eq_empty_or_nonempty with hemp | ⟨w₀, hw₀E, hw₀c⟩
      · rw [hemp, measure_empty]; exact bot_le
      have hsub : cell a ⊆ E ∩ Metric.ball w₀ D := by
        intro w ⟨hwE, hwc⟩
        refine ⟨hwE, Metric.mem_ball.mpr ?_⟩
        rw [dist_eq_norm]
        have hsq : ‖w - w₀‖ ^ 2 < D ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          calc ∑ j : Fin m, ‖(w - w₀) j‖ ^ 2
              ≤ ∑ _j : Fin m, (2 * D / N) ^ 2 := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                rw [PiLp.sub_apply, Real.norm_eq_abs]
                have h1 := hwc j; have h2 := hw₀c j
                have habs : |w j - w₀ j| ≤ 2 * D / N := by
                  rw [abs_le]; constructor <;> linarith
                exact pow_le_pow_left₀ (abs_nonneg _) habs 2
            _ = (m : ℝ) * (2 * D / N) ^ 2 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ = ((4 * (m : ℝ)) / (N : ℝ) ^ 2) * D ^ 2 := by ring
            _ < 1 * D ^ 2 := by
                refine mul_lt_mul_of_pos_right ?_ (sq_pos_of_pos hD_pos)
                rw [div_lt_one (sq_pos_of_pos hN_pos)]
                have hN_cast : (N : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast rfl
                rw [hN_cast]; nlinarith
            _ = D ^ 2 := one_mul _
        exact lt_of_pow_lt_pow_left₀ 2 hD_pos.le hsq
      exact (measure_mono hsub).trans (hE.upper_bound hw₀E hD_pos hD_le_ediam)
    calc μH[d] (E ∩ Metric.closedBall z r)
        ≤ μH[d] E := measure_mono inter_subset_left
      _ ≤ μH[d] (⋃ a : Fin m → Fin N, cell a) := measure_mono hcov
      _ ≤ ∑' a : Fin m → Fin N, μH[d] (cell a) := measure_iUnion_le _
      _ = ∑ a : Fin m → Fin N, μH[d] (cell a) := tsum_fintype _
      _ ≤ ∑ _a : Fin m → Fin N, ENNReal.ofReal (C * D ^ d) :=
          Finset.sum_le_sum fun a _ ↦ hcell_le a
      _ = ENNReal.ofReal (((N : ℝ) ^ m) * (C * D ^ d)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, Nat.cast_pow,
            ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (((N : ℝ) ^ m) * C * (3 : ℝ) ^ d * r ^ d) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hDd : D ^ d ≤ (3 * r) ^ d := pow_le_pow_left₀ hD_pos.le hD_lt.le d
          rw [mul_pow] at hDd
          have h1 : (N : ℝ) ^ m * (C * D ^ d) ≤ (N : ℝ) ^ m * (C * ((3 : ℝ) ^ d * r ^ d)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDd hC_pos.le) (by positivity)
          linarith

/-- **Degenerate-cube Hausdorff covering.** If $g : \mathbb{R}^d \to \mathbb{R}^m$ is approximated
within $\delta 2^k$ on $Q(k, m_0)$ by $v \mapsto b + L(v)$ with $\|L\| \le M_2$ and $L$ shrinks some
unit vector $v_0$ to norm $\le \delta$ ($0 < \delta \le 1$), then
$\mathcal{H}^d(E \cap g(Q(k, m_0))) \le C_{\mathrm{deg}} \cdot \delta \cdot (2^k)^d$, uniformly
for all $d \ge 1$ (including $d = 1$). -/
theorem hausdorffMeasure_image_cube_le_of_degenerate {m d : ℕ} (hd : 1 ≤ d)
    {C M₂ : ℝ} (hC : 0 < C) (hM₂ : 0 < M₂) :
    ∃ C_deg : ℝ, 0 < C_deg ∧
      ∀ ⦃E : Set (EuclideanSpace ℝ (Fin m))⦄, IsADRegularSetWith d C E →
        ∀ ⦃g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)⦄
          ⦃k : ℤ⦄ ⦃m₀ : Fin d → ℤ⦄ ⦃δ : ℝ⦄, 0 < δ → δ ≤ 1 →
          ∀ ⦃b : EuclideanSpace ℝ (Fin m)⦄
            ⦃L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)⦄,
            ‖L‖ ≤ M₂ →
            (∀ u ∈ euclidDyadicCube d k m₀, ‖g u - (b + L u)‖ ≤ δ * (2 : ℝ) ^ k) →
            (∃ v₀ : EuclideanSpace ℝ (Fin d), ‖v₀‖ = 1 ∧ ‖L v₀‖ ≤ δ) →
            μH[d] (E ∩ g '' euclidDyadicCube d k m₀) ≤
              ENNReal.ofReal (C_deg * δ * ((2 : ℝ) ^ k) ^ d) := by
  let C_up : ℝ := ((2 * m + 1 : ℕ) : ℝ) ^ m * C * (3 : ℝ) ^ d
  have hCup_pos : 0 < C_up := by positivity
  let C_deg : ℝ := (2 * (M₂ * d + 2)) ^ (d - 1) * C_up * (Real.sqrt d + 2) ^ d
  refine ⟨C_deg, by positivity, ?_⟩
  intro E hE g k m₀ δ hδ_pos hδ_le1 b L hL_le happrox ⟨v₀, hv₀, hLv₀⟩
  have hk_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  let u₀ : EuclideanSpace ℝ (Fin d) := euclidDyadicCenter d k m₀
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := (Submodule.span ℝ {v₀})ᗮ
  have hv₀_ne : v₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at hv₀; linarith
  have hfin_span : finrank ℝ (Submodule.span ℝ {v₀}) = 1 := finrank_span_singleton hv₀_ne
  have hfin_W : finrank ℝ W = d - 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {v₀})
    rw [hfin_span, finrank_euclideanSpace_fin] at hsum
    dsimp only [W]; omega
  let B : OrthonormalBasis (Fin (finrank ℝ W)) ℝ W := stdOrthonormalBasis ℝ W
  let N : ℕ := Nat.ceil (M₂ * d / δ) + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hM₂d_le : M₂ * (d : ℝ) / (N : ℝ) ≤ δ := by
    rw [div_le_iff₀ hN_pos]
    have h1 : M₂ * (d : ℝ) / δ ≤ (N : ℝ) := by
      dsimp [N]; push_cast; linarith [Nat.le_ceil (M₂ * d / δ)]
    linarith [(div_le_iff₀ hδ_pos).mp h1]
  have hNδ_le : (N : ℝ) * δ ≤ M₂ * (d : ℝ) + 2 := by
    have h1 : (Nat.ceil (M₂ * d / δ) : ℝ) < M₂ * d / δ + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2 : (N : ℝ) ≤ M₂ * d / δ + 2 := by dsimp [N]; push_cast; linarith
    calc (N : ℝ) * δ ≤ (M₂ * d / δ + 2) * δ := mul_le_mul_of_nonneg_right h2 hδ_pos.le
      _ = M₂ * d + 2 * δ := by field_simp [hδ_pos.ne']
      _ ≤ M₂ * d + 2 := by linarith
  let step : ℝ := Real.sqrt d * (2 : ℝ) ^ k / (N : ℝ)
  have hstep_pos : 0 < step := by positivity
  let wGrid : (Fin (finrank ℝ W) → Fin (2 * N)) → EuclideanSpace ℝ (Fin d) := fun a ↦
    ∑ i : Fin (finrank ℝ W),
      (-Real.sqrt d * (2 : ℝ) ^ k + ((a i : ℝ) + 1 / 2) * step) •
        (B i : EuclideanSpace ℝ (Fin d))
  let rad : ℝ := (Real.sqrt d + 2) * δ * (2 : ℝ) ^ k
  have hrad_pos : 0 < rad := by positivity
  have hcov : E ∩ g '' euclidDyadicCube d k m₀ ⊆
      ⋃ a : Fin (finrank ℝ W) → Fin (2 * N),
        E ∩ Metric.closedBall (b + L u₀ + L (wGrid a)) rad := by
    rintro y ⟨hyE, u, huQ, rfl⟩
    have hu_norm : ‖u - u₀‖ ≤ Real.sqrt d * (2 : ℝ) ^ k := by
      have hsq : ‖u - u₀‖ ^ 2 ≤ (Real.sqrt d * (2 : ℝ) ^ k) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ j : Fin d, ‖(u - u₀) j‖ ^ 2
            ≤ ∑ _j : Fin d, ((2 : ℝ) ^ k) ^ 2 := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [PiLp.sub_apply, Real.norm_eq_abs]
              have huj := huQ j
              have hu₀j : u₀ j = ((m₀ j : ℝ) + 1 / 2) * (2 : ℝ) ^ k := rfl
              have habs : |u j - u₀ j| ≤ (2 : ℝ) ^ k := by
                rw [hu₀j, abs_le]; constructor <;> linarith
              exact pow_le_pow_left₀ (abs_nonneg _) habs 2
          _ = (d : ℝ) * ((2 : ℝ) ^ k) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = (Real.sqrt d * (2 : ℝ) ^ k) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      exact le_of_sq_le_sq hsq (by positivity)
    let t : ℝ := ⟪v₀, u - u₀⟫
    let w_vec : EuclideanSpace ℝ (Fin d) := (u - u₀) - t • v₀
    have hw_orth : w_vec ∈ W := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      dsimp [w_vec, t]
      rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hv₀,
        real_inner_comm (u - u₀) v₀]
      simp
    let wW : W := ⟨w_vec, hw_orth⟩
    have ht_le : |t| ≤ Real.sqrt d * (2 : ℝ) ^ k := by
      calc |t| = |⟪v₀, u - u₀⟫| := rfl
        _ ≤ ‖v₀‖ * ‖u - u₀‖ := abs_real_inner_le_norm v₀ (u - u₀)
        _ = ‖u - u₀‖ := by rw [hv₀, one_mul]
        _ ≤ Real.sqrt d * (2 : ℝ) ^ k := hu_norm
    have hw_norm : ‖wW‖ ≤ Real.sqrt d * (2 : ℝ) ^ k := by
      have hpyth : ‖u - u₀‖ ^ 2 = ‖t • v₀‖ ^ 2 + ‖w_vec‖ ^ 2 := by
        have hsum : u - u₀ = t • v₀ + w_vec := by dsimp [w_vec]; abel
        have hinner0 : ⟪t • v₀, w_vec⟫ = 0 := by
          rw [inner_smul_left]
          have h0 : ⟪v₀, w_vec⟫ = 0 :=
            Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw_orth
          simp [h0]
        conv_lhs => rw [hsum]
        rw [norm_add_sq_real, hinner0]; ring
      have hw_le : ‖w_vec‖ ≤ ‖u - u₀‖ :=
        le_of_sq_le_sq (by linarith [sq_nonneg ‖t • v₀‖]) (norm_nonneg _)
      exact hw_le.trans hu_norm
    have hcoord_a : ∀ i : Fin (finrank ℝ W), ∃ a : Fin (2 * N),
        |⟪B i, wW⟫ - (-Real.sqrt d * (2 : ℝ) ^ k + ((a : ℝ) + 1 / 2) * step)| ≤
          step / 2 := by
      intro i
      let c : ℝ := ⟪B i, wW⟫
      have hc_abs : |c| ≤ Real.sqrt d * (2 : ℝ) ^ k := by
        calc |c| ≤ ‖B i‖ * ‖wW‖ := abs_real_inner_le_norm (B i) wW
          _ = ‖wW‖ := by rw [B.orthonormal.1 i, one_mul]
          _ ≤ Real.sqrt d * (2 : ℝ) ^ k := hw_norm
      have hc_lo : -Real.sqrt d * (2 : ℝ) ^ k ≤ c := by linarith [(abs_le.mp hc_abs).1]
      have hc_hi : c ≤ Real.sqrt d * (2 : ℝ) ^ k := (abs_le.mp hc_abs).2
      let q : ℝ := (c + Real.sqrt d * (2 : ℝ) ^ k) / step
      have hq_nn : 0 ≤ q := div_nonneg (by linarith) hstep_pos.le
      have hq_le : q ≤ ((2 * N : ℕ) : ℝ) := by
        dsimp [q, step]
        rw [div_le_iff₀ hstep_pos]
        have hmul : ((2 * N : ℕ) : ℝ) * (Real.sqrt d * (2 : ℝ) ^ k / (N : ℝ)) =
            2 * Real.sqrt d * (2 : ℝ) ^ k := by push_cast; field_simp [hN_pos.ne']
        linarith
      let idx : ℕ := min (Nat.floor q) (2 * N - 1)
      have hidx_lt : idx < 2 * N := (min_le_right _ _).trans_lt (Nat.sub_lt (by omega) one_pos)
      refine ⟨⟨idx, hidx_lt⟩, ?_⟩
      have hlo_q : (idx : ℝ) ≤ q :=
        (by exact_mod_cast min_le_left _ _ : (idx : ℝ) ≤ (Nat.floor q : ℝ)).trans
          (Nat.floor_le hq_nn)
      have hhi_q : q ≤ (idx : ℝ) + 1 := by
        by_cases hfl : Nat.floor q ≤ 2 * N - 1
        · rw [show idx = Nat.floor q from min_eq_left hfl]
          exact (Nat.lt_floor_add_one q).le
        · rw [show idx = 2 * N - 1 from min_eq_right (by omega)]
          have h1 : ((2 * N - 1 : ℕ) : ℝ) + 1 = ((2 * N : ℕ) : ℝ) := by
            exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ 2 * N)
          linarith
      have hlo_c : (idx : ℝ) * step ≤ c + Real.sqrt d * (2 : ℝ) ^ k :=
        (le_div_iff₀ hstep_pos).mp hlo_q
      have hhi_c : c + Real.sqrt d * (2 : ℝ) ^ k ≤ ((idx : ℝ) + 1) * step :=
        (div_le_iff₀ hstep_pos).mp hhi_q
      rw [abs_le]; constructor <;> linarith
    choose a ha using hcoord_a
    refine Set.mem_iUnion.mpr ⟨a, hyE, Metric.mem_closedBall.mpr ?_⟩
    rw [dist_eq_norm]
    let wGridW : W := ∑ i : Fin (finrank ℝ W),
      (-Real.sqrt d * (2 : ℝ) ^ k + ((a i : ℝ) + 1 / 2) * step) • B i
    have hwGrid_coe : (wGridW : EuclideanSpace ℝ (Fin d)) = wGrid a := by
      simp [wGridW, wGrid]
    have hdiff_w : ‖w_vec - wGrid a‖ ≤ (d : ℝ) / (2 * (N : ℝ)) * (2 : ℝ) ^ k := by
      have hcoe : w_vec - wGrid a = ((wW - wGridW : W) : EuclideanSpace ℝ (Fin d)) := by
        rw [Submodule.coe_sub, hwGrid_coe]
      rw [hcoe]
      change ‖wW - wGridW‖ ≤ (d : ℝ) / (2 * (N : ℝ)) * (2 : ℝ) ^ k
      have hsq : ‖wW - wGridW‖ ^ 2 ≤ ((d : ℝ) / (2 * (N : ℝ)) * (2 : ℝ) ^ k) ^ 2 := by
        rw [← B.repr.norm_map (wW - wGridW), EuclideanSpace.norm_sq_eq]
        calc ∑ i : Fin (finrank ℝ W), ‖B.repr (wW - wGridW) i‖ ^ 2
            ≤ ∑ _i : Fin (finrank ℝ W), (step / 2) ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hcoord : B.repr (wW - wGridW) i =
                  ⟪B i, wW⟫ - (-Real.sqrt d * (2 : ℝ) ^ k +
                    ((a i : ℝ) + 1 / 2) * step) := by
                rw [map_sub, PiLp.sub_apply, B.repr_apply_apply,
                  show wGridW = ∑ j, (-Real.sqrt d * (2 : ℝ) ^ k +
                    ((a j : ℝ) + 1 / 2) * step) • B j from rfl,
                  _root_.map_sum]
                simp [B.repr_self, Pi.single_apply]
              rw [hcoord, Real.norm_eq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (ha i) 2
          _ = (finrank ℝ W : ℝ) * (step / 2) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ (d : ℝ) * (step / 2) ^ 2 := by
              refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              exact_mod_cast (hfin_W ▸ Nat.sub_le d 1)
          _ = ((d : ℝ) / (2 * (N : ℝ)) * (2 : ℝ) ^ k) ^ 2 := by
              dsimp [step]
              rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
              ring
      exact le_of_sq_le_sq hsq (by positivity)
    have hL_diff : ‖L (u - u₀) - L (wGrid a)‖ ≤ (Real.sqrt d + 1) * δ * (2 : ℝ) ^ k := by
      have hdecomp : u - u₀ - wGrid a = t • v₀ + (w_vec - wGrid a) := by
        dsimp [w_vec]; abel
      rw [← map_sub, hdecomp, map_add, map_smul]
      have h1 : ‖t • L v₀‖ ≤ Real.sqrt d * δ * (2 : ℝ) ^ k := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |t| * ‖L v₀‖ ≤ (Real.sqrt d * (2 : ℝ) ^ k) * δ :=
              mul_le_mul ht_le hLv₀ (norm_nonneg _) (by positivity)
          _ = Real.sqrt d * δ * (2 : ℝ) ^ k := by ring
      have h2 : ‖L (w_vec - wGrid a)‖ ≤ δ * (2 : ℝ) ^ k := by
        calc ‖L (w_vec - wGrid a)‖
            ≤ ‖L‖ * ‖w_vec - wGrid a‖ := L.le_opNorm _
          _ ≤ M₂ * ((d : ℝ) / (2 * (N : ℝ)) * (2 : ℝ) ^ k) :=
              mul_le_mul hL_le hdiff_w (norm_nonneg _) hM₂.le
          _ = (M₂ * (d : ℝ) / (N : ℝ)) * ((2 : ℝ) ^ k / 2) := by ring
          _ ≤ δ * ((2 : ℝ) ^ k) := by
              refine mul_le_mul hM₂d_le (by linarith) (by positivity) hδ_pos.le
      calc ‖t • L v₀ + L (w_vec - wGrid a)‖
          ≤ ‖t • L v₀‖ + ‖L (w_vec - wGrid a)‖ := norm_add_le _ _
        _ ≤ Real.sqrt d * δ * (2 : ℝ) ^ k + δ * (2 : ℝ) ^ k := add_le_add h1 h2
        _ = (Real.sqrt d + 1) * δ * (2 : ℝ) ^ k := by ring
    have hsplit : g u - (b + L u₀ + L (wGrid a)) =
        (g u - (b + L u)) + (L (u - u₀) - L (wGrid a)) := by
      rw [map_sub]; abel
    rw [hsplit]
    calc ‖(g u - (b + L u)) + (L (u - u₀) - L (wGrid a))‖
        ≤ ‖g u - (b + L u)‖ + ‖L (u - u₀) - L (wGrid a)‖ := norm_add_le _ _
      _ ≤ δ * (2 : ℝ) ^ k + (Real.sqrt d + 1) * δ * (2 : ℝ) ^ k :=
          add_le_add (happrox u huQ) hL_diff
      _ = rad := by dsimp [rad]; ring
  calc μH[d] (E ∩ g '' euclidDyadicCube d k m₀)
      ≤ μH[d] (⋃ a : Fin (finrank ℝ W) → Fin (2 * N),
          E ∩ Metric.closedBall (b + L u₀ + L (wGrid a)) rad) := measure_mono hcov
    _ ≤ ∑' a : Fin (finrank ℝ W) → Fin (2 * N),
          μH[d] (E ∩ Metric.closedBall (b + L u₀ + L (wGrid a)) rad) := measure_iUnion_le _
    _ = ∑ a : Fin (finrank ℝ W) → Fin (2 * N),
          μH[d] (E ∩ Metric.closedBall (b + L u₀ + L (wGrid a)) rad) := tsum_fintype _
    _ ≤ ∑ _a : Fin (finrank ℝ W) → Fin (2 * N),
          ENNReal.ofReal (C_up * rad ^ d) :=
        Finset.sum_le_sum fun a _ ↦ hE.upper_bound_closedBall_all_radius hd _ hrad_pos
    _ = ENNReal.ofReal (((2 * N : ℕ) : ℝ) ^ (d - 1) * (C_up * rad ^ d)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, hfin_W, nsmul_eq_mul, ← ENNReal.ofReal_natCast, Nat.cast_pow,
          ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (C_deg * δ * ((2 : ℝ) ^ k) ^ d) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hδ_pow : δ ^ d = δ ^ (d - 1) * δ := by
          conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
        have hpow_le : ((2 * N : ℕ) : ℝ) ^ (d - 1) * δ ^ (d - 1) ≤
            (2 * (M₂ * d + 2)) ^ (d - 1) := by
          rw [← mul_pow]
          refine pow_le_pow_left₀ (by positivity) ?_ (d - 1)
          push_cast; linarith
        dsimp [rad, C_deg]
        rw [mul_pow, mul_pow, hδ_pow]
        have hre : ((2 * N : ℕ) : ℝ) ^ (d - 1) *
            (C_up * ((Real.sqrt d + 2) ^ d * (δ ^ (d - 1) * δ) * ((2 : ℝ) ^ k) ^ d)) =
            (((2 * N : ℕ) : ℝ) ^ (d - 1) * δ ^ (d - 1)) *
            (C_up * (Real.sqrt d + 2) ^ d * δ * ((2 : ℝ) ^ k) ^ d) := by ring
        rw [hre]
        have hre2 :
            (2 * (M₂ * ↑d + 2)) ^ (d - 1) * C_up *
              (√↑d + 2) ^ d * δ * ((2 : ℝ) ^ k) ^ d =
            (2 * (M₂ * ↑d + 2)) ^ (d - 1) *
              (C_up * (√↑d + 2) ^ d * δ * ((2 : ℝ) ^ k) ^ d) := by ring
        rw [hre2]
        exact mul_le_mul_of_nonneg_right hpow_le (by positivity)

end UpperADRAndDegenerateCubes

section DyadicNestingAndBPBI

/-- Dyadic cube index containing `u : EuclideanSpace ℝ (Fin d)` at scale $2^k$. -/
noncomputable def euclidDyadicIdx {d : ℕ} (k : ℤ)
    (u : EuclideanSpace ℝ (Fin d)) : Fin d → ℤ :=
  fun j ↦ ⌊u j / (2 : ℝ) ^ k⌋

theorem mem_euclidDyadicCube_idx {d : ℕ} (k : ℤ) (u : EuclideanSpace ℝ (Fin d)) :
    u ∈ euclidDyadicCube d k (euclidDyadicIdx k u) := by
  intro j
  have hk : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  exact ⟨(le_div_iff₀ hk).mp (Int.floor_le _), (div_lt_iff₀ hk).mp (Int.lt_floor_add_one _)⟩

theorem euclidDyadicIdx_eq_of_mem {d : ℕ} {k : ℤ} {m : Fin d → ℤ}
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ euclidDyadicCube d k m) :
    euclidDyadicIdx k u = m := by
  ext j
  have hk : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  exact Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hk).mpr (hu j).1, (div_lt_iff₀ hk).mpr (hu j).2⟩

/-- Dyadic nesting: if $k_1 < k_2$ and $Q(k_1, m_1)$ meets $Q(k_2, m_2)$, then
$Q(k_1, m_1) \subseteq Q(k_2, m_2)$. -/
theorem euclidDyadicCube_subset_of_lt_of_nonempty {d : ℕ} {k₁ k₂ : ℤ} (hk : k₁ < k₂)
    {m₁ m₂ : Fin d → ℤ}
    (hne : (euclidDyadicCube d k₁ m₁ ∩ euclidDyadicCube d k₂ m₂).Nonempty) :
    euclidDyadicCube d k₁ m₁ ⊆ euclidDyadicCube d k₂ m₂ := by
  obtain ⟨w, hw₁, hw₂⟩ := hne
  let s : ℕ := (k₂ - k₁).toNat
  have hs : (k₂ : ℤ) = k₁ + (s : ℤ) := by omega
  have h2_eq : (2 : ℝ) ^ k₂ = (2 : ℝ) ^ s * (2 : ℝ) ^ k₁ := by
    rw [hs, zpow_add₀ two_ne_zero, zpow_natCast, mul_comm]
  have hk₁ : (0 : ℝ) < (2 : ℝ) ^ k₁ := by positivity
  intro u hu j
  have h1w := hw₁ j; have h2w := hw₂ j; have h1u := hu j
  rw [h2_eq] at h2w ⊢
  have hlo_real : ((m₂ j * (2 ^ s : ℕ) : ℤ) : ℝ) < ((m₁ j + 1 : ℤ) : ℝ) := by
    have ha : ((m₂ j * (2 ^ s : ℕ) : ℤ) : ℝ) * (2 : ℝ) ^ k₁ <
        ((m₁ j + 1 : ℤ) : ℝ) * (2 : ℝ) ^ k₁ := by
      push_cast; linarith
    exact lt_of_mul_lt_mul_right ha hk₁.le
  have hhi_real : ((m₁ j : ℤ) : ℝ) < (((m₂ j + 1) * (2 ^ s : ℕ) : ℤ) : ℝ) := by
    have ha : ((m₁ j : ℤ) : ℝ) * (2 : ℝ) ^ k₁ <
        (((m₂ j + 1) * (2 ^ s : ℕ) : ℤ) : ℝ) * (2 : ℝ) ^ k₁ := by
      push_cast; linarith
    exact lt_of_mul_lt_mul_right ha hk₁.le
  have hlo_int : m₂ j * (2 ^ s : ℕ) ≤ m₁ j := by
    have : m₂ j * (2 ^ s : ℕ) < m₁ j + 1 := by exact_mod_cast hlo_real
    omega
  have hhi_int : m₁ j + 1 ≤ (m₂ j + 1) * (2 ^ s : ℕ) := by
    have : m₁ j < (m₂ j + 1) * (2 ^ s : ℕ) := by exact_mod_cast hhi_real
    omega
  have hlo_r : (m₂ j : ℝ) * (2 : ℝ) ^ s ≤ (m₁ j : ℝ) := by exact_mod_cast hlo_int
  have hhi_r : (m₁ j : ℝ) + 1 ≤ ((m₂ j : ℝ) + 1) * (2 : ℝ) ^ s := by
    exact_mod_cast hhi_int
  constructor
  · calc (m₂ j : ℝ) * ((2 : ℝ) ^ s * (2 : ℝ) ^ k₁)
        = ((m₂ j : ℝ) * (2 : ℝ) ^ s) * (2 : ℝ) ^ k₁ := by ring
      _ ≤ (m₁ j : ℝ) * (2 : ℝ) ^ k₁ := mul_le_mul_of_nonneg_right hlo_r hk₁.le
      _ ≤ u j := h1u.1
  · calc u j < ((m₁ j : ℝ) + 1) * (2 : ℝ) ^ k₁ := h1u.2
      _ ≤ (((m₂ j : ℝ) + 1) * (2 : ℝ) ^ s) * (2 : ℝ) ^ k₁ :=
          mul_le_mul_of_nonneg_right hhi_r hk₁.le
      _ = ((m₂ j : ℝ) + 1) * ((2 : ℝ) ^ s * (2 : ℝ) ^ k₁) := by ring

/-- Extract a pairwise disjoint maximal subfamily with the same union from any family of dyadic
cubes bounded above in scale by `k₀`. -/
theorem exists_maximal_dyadic_subfamily {d : ℕ} (k₀ : ℤ)
    (𝒟 : Set (ℤ × (Fin d → ℤ))) (hbound : ∀ p ∈ 𝒟, p.1 ≤ k₀) :
    ∃ 𝒟_max : Set (ℤ × (Fin d → ℤ)), 𝒟_max ⊆ 𝒟 ∧
      (⋃ p ∈ 𝒟, euclidDyadicCube d p.1 p.2) =
        (⋃ p ∈ 𝒟_max, euclidDyadicCube d p.1 p.2) ∧
      𝒟_max.Pairwise fun p q ↦ Disjoint (euclidDyadicCube d p.1 p.2)
        (euclidDyadicCube d q.1 q.2) := by
  let 𝒟_max : Set (ℤ × (Fin d → ℤ)) :=
    {p ∈ 𝒟 | ∀ q ∈ 𝒟, p.1 < q.1 →
      Disjoint (euclidDyadicCube d p.1 p.2) (euclidDyadicCube d q.1 q.2)}
  refine ⟨𝒟_max, fun _ hp ↦ hp.1, Set.Subset.antisymm ?_ ?_, ?_⟩
  · intro u hu
    obtain ⟨p, hp𝒟, hup⟩ := Set.mem_iUnion₂.mp hu
    classical
    have hex : ∃ n : ℕ, ∃ m' : Fin d → ℤ, (k₀ - (n : ℤ), m') ∈ 𝒟 ∧
        u ∈ euclidDyadicCube d (k₀ - (n : ℤ)) m' := by
      refine ⟨(k₀ - p.1).toNat, p.2, ?_⟩
      have heq : k₀ - ((k₀ - p.1).toNat : ℤ) = p.1 := by
        have := hbound p hp𝒟; omega
      rw [heq]
      exact ⟨hp𝒟, hup⟩
    let n₀ : ℕ := Nat.find hex
    obtain ⟨m₀, hm₀𝒟, hum₀⟩ := Nat.find_spec hex
    refine Set.mem_iUnion₂.mpr ⟨(k₀ - (n₀ : ℤ), m₀), ⟨hm₀𝒟, ?_⟩, hum₀⟩
    intro q hq𝒟 hlt
    rw [Set.disjoint_left]
    intro w hw₁ hw₂
    have hsub := euclidDyadicCube_subset_of_lt_of_nonempty hlt ⟨w, hw₁, hw₂⟩
    have huq : u ∈ euclidDyadicCube d q.1 q.2 := hsub hum₀
    let n₁ : ℕ := (k₀ - q.1).toNat
    have hq_le := hbound q hq𝒟
    have hn₁_eq : k₀ - (n₁ : ℤ) = q.1 := by omega
    have hn₁_lt : n₁ < n₀ := by omega
    exact Nat.find_min hex hn₁_lt ⟨q.2, hn₁_eq.symm ▸ hq𝒟, hn₁_eq.symm ▸ huq⟩
  · exact Set.biUnion_subset_biUnion_left fun _ hp ↦ hp.1
  · intro p hp q hq hne
    rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
    · exact hp.2 q hq.1 hlt
    · rw [Set.disjoint_left]
      intro u hup huq
      apply hne
      have hm1 := euclidDyadicIdx_eq_of_mem hup
      have hm2 := euclidDyadicIdx_eq_of_mem huq
      rw [heq] at hm1
      exact Prod.ext heq (hm1.symm.trans hm2)
    · exact (hq.2 p hp.1 hgt).symm

end DyadicNestingAndBPBI

section OrthogonalEmbeddingAndAreaFormula

/-- Concatenate $x \in \mathbb{R}^m$ and $w \in \mathbb{R}^d$ into $\mathbb{R}^{m + d}$. -/
def euclidAppend {m d : ℕ} (x : EuclideanSpace ℝ (Fin m)) (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (m + d)) :=
  WithLp.toLp 2 (Fin.append (WithLp.ofLp x) (WithLp.ofLp w))

/-- Isometric embedding $\mathbb{R}^m \hookrightarrow \mathbb{R}^{m + d}$, $x \mapsto (x, 0)$. -/
def euclidEmbedLeft {m d : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (m + d)) :=
  euclidAppend x 0

/-- Orthogonal projection $\mathbb{R}^{m + d} \to \mathbb{R}^m$ onto the first $m$ coordinates. -/
def euclidProjLeft {m d : ℕ} (z : EuclideanSpace ℝ (Fin (m + d))) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i : Fin m ↦ z (Fin.castAdd d i))

/-- Orthogonal projection $\mathbb{R}^{m + d} \to \mathbb{R}^d$ onto the last $d$ coordinates. -/
def euclidProjRight {m d : ℕ} (z : EuclideanSpace ℝ (Fin (m + d))) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j : Fin d ↦ z (Fin.natAdd m j))

@[simp] theorem euclidAppend_castAdd {m d : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    euclidAppend x w (Fin.castAdd d i) = x i := by
  simp [euclidAppend]

@[simp] theorem euclidAppend_natAdd {m d : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    euclidAppend x w (Fin.natAdd m j) = w j := by
  simp [euclidAppend]

@[simp] theorem euclidProjLeft_euclidAppend {m d : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin d)) : euclidProjLeft (euclidAppend x w) = x := by
  ext i; simp [euclidProjLeft]

@[simp] theorem euclidProjRight_euclidAppend {m d : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin d)) : euclidProjRight (euclidAppend x w) = w := by
  ext j; simp [euclidProjRight]

@[simp] theorem euclidProjLeft_euclidEmbedLeft {m d : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    euclidProjLeft (euclidEmbedLeft (d := d) x) = x :=
  euclidProjLeft_euclidAppend x 0

@[simp] theorem euclidProjRight_euclidEmbedLeft {m d : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    euclidProjRight (euclidEmbedLeft (d := d) x) = 0 :=
  euclidProjRight_euclidAppend x 0

theorem euclidAppend_sub {m d : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin m))
    (w₁ w₂ : EuclideanSpace ℝ (Fin d)) :
    euclidAppend (x₁ - x₂) (w₁ - w₂) = euclidAppend x₁ w₁ - euclidAppend x₂ w₂ := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp [PiLp.sub_apply]
  · simp [PiLp.sub_apply]

theorem euclidAppend_add {m d : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin m))
    (w₁ w₂ : EuclideanSpace ℝ (Fin d)) :
    euclidAppend (x₁ + x₂) (w₁ + w₂) = euclidAppend x₁ w₁ + euclidAppend x₂ w₂ := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp [PiLp.add_apply]
  · simp [PiLp.add_apply]

theorem euclidAppend_smul {m d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin d)) :
    euclidAppend (c • x) (c • w) = c • euclidAppend x w := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp [PiLp.smul_apply]
  · simp [PiLp.smul_apply]

theorem euclidAppend_proj {m d : ℕ} (z : EuclideanSpace ℝ (Fin (m + d))) :
    euclidAppend (euclidProjLeft (m := m) (d := d) z)
      (euclidProjRight (m := m) (d := d) z) = z := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp [euclidProjLeft]
  · simp [euclidProjRight]

theorem norm_sq_euclidAppend {m d : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin d)) :
    ‖euclidAppend x w‖ ^ 2 = ‖x‖ ^ 2 + ‖w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ by simp
  · refine Finset.sum_congr rfl fun j _ ↦ by simp

theorem norm_left_le_norm_euclidAppend {m d : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin d)) : ‖x‖ ≤ ‖euclidAppend x w‖ :=
  le_of_sq_le_sq (by rw [norm_sq_euclidAppend]; linarith [sq_nonneg ‖w‖]) (norm_nonneg _)

theorem norm_right_le_norm_euclidAppend {m d : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin d)) : ‖w‖ ≤ ‖euclidAppend x w‖ :=
  le_of_sq_le_sq (by rw [norm_sq_euclidAppend]; linarith [sq_nonneg ‖x‖]) (norm_nonneg _)

theorem norm_euclidAppend_le_add {m d : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin d)) : ‖euclidAppend x w‖ ≤ ‖x‖ + ‖w‖ := by
  have hsq : ‖euclidAppend x w‖ ^ 2 ≤ (‖x‖ + ‖w‖) ^ 2 := by
    rw [norm_sq_euclidAppend]; nlinarith [norm_nonneg x, norm_nonneg w]
  exact le_of_sq_le_sq hsq (by positivity)

theorem isometry_euclidEmbedLeft {m d : ℕ} :
    Isometry (euclidEmbedLeft (m := m) (d := d)) := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, euclidEmbedLeft, euclidEmbedLeft, ← euclidAppend_sub, sub_self]
  have hsq : ‖euclidAppend (x - y) (0 : EuclideanSpace ℝ (Fin d))‖ ^ 2 = ‖x - y‖ ^ 2 := by
    rw [norm_sq_euclidAppend, norm_zero, zero_pow two_ne_zero, add_zero]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem range_euclidEmbedLeft {m d : ℕ} :
    Set.range (euclidEmbedLeft (m := m) (d := d)) =
      {z : EuclideanSpace ℝ (Fin (m + d)) | ∀ j : Fin d, z (Fin.natAdd m j) = 0} := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩ j; simp [euclidEmbedLeft]
  · intro hz
    refine ⟨euclidProjLeft z, ?_⟩
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp [euclidEmbedLeft, euclidProjLeft]
    · simp [euclidEmbedLeft, hz j]

theorem isClosed_range_euclidEmbedLeft {m d : ℕ} :
    IsClosed (Set.range (euclidEmbedLeft (m := m) (d := d))) := by
  rw [range_euclidEmbedLeft]
  have heq : {z : EuclideanSpace ℝ (Fin (m + d)) | ∀ j : Fin d, z (Fin.natAdd m j) = 0} =
      ⋂ j : Fin d, {z | z (Fin.natAdd m j) = 0} := by ext z; simp
  rw [heq]
  exact isClosed_iInter fun j ↦ isClosed_eq (PiLp.continuous_apply 2 _ _) continuous_const

/-- Any global bi-Lipschitz image $\Gamma = \mathrm{range}(f) \subseteq \mathbb{R}^N$ of
$\mathbb{R}^d$ ($d \ge 1$) is globally $(d, C_\Gamma)$-ADR with infinite diameter, where $C_\Gamma$
depends only on $(d, L_1, L_2)$. -/
theorem isADRegularSetWith_range_of_bilipschitz {d N : ℕ} (hd : 1 ≤ d) {L₁ L₂ : ℝ≥0}
    (hL₁ : 0 < (L₁ : ℝ)) (hL₂ : 0 < (L₂ : ℝ))
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
    (hf_lip : LipschitzWith L₁ f) (hf_anti : AntilipschitzWith L₂ f) :
    let ω : ℝ := (μH[d] (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
    let C_Γ : ℝ := max ((L₁ : ℝ) ^ d * (L₂ : ℝ) ^ d * ω + 1)
      ((L₂ : ℝ) ^ d * (L₁ : ℝ) ^ d / ω + 1)
    IsADRegularSetWith d C_Γ (Set.range f) ∧ Metric.ediam (Set.range f) = ⊤ := by
  intro ω C_Γ
  have hω_pos : 0 < ω :=
    ENNReal.toReal_pos (hausdorffMeasure_unitBall_pos d).ne' (hausdorffMeasure_unitBall_lt_top d).ne
  have hω_eq : ENNReal.ofReal ω = μH[d] (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ENNReal.ofReal_toReal (hausdorffMeasure_unitBall_lt_top d).ne
  have hC_pos : 0 < C_Γ := lt_max_of_lt_left (by positivity)
  have hclosed : IsClosed (Set.range f) := hf_anti.isClosed_range hf_lip.uniformContinuous
  have hediam : Metric.ediam (Set.range f) = ⊤ := by
    rw [eq_top_iff]
    by_contra hlt
    push Not at hlt
    have hfin : Metric.ediam (Set.range f) ≠ ⊤ := hlt.ne
    let R : ℝ := ((Metric.ediam (Set.range f)).toReal + 1) * (L₂ : ℝ)
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
    have hdist_le : dist (f (R • e₀)) (f 0) ≤ (Metric.ediam (Set.range f)).toReal := by
      have hmem1 : f (R • e₀) ∈ Set.range f := ⟨R • e₀, rfl⟩
      have hmem0 : f 0 ∈ Set.range f := ⟨0, rfl⟩
      have h1 : edist (f (R • e₀)) (f 0) ≤ Metric.ediam (Set.range f) :=
        Metric.edist_le_ediam_of_mem hmem1 hmem0
      rw [edist_dist] at h1
      have h2 := ENNReal.toReal_mono hfin h1
      rwa [ENNReal.toReal_ofReal dist_nonneg] at h2
    have hanti := hf_anti.le_mul_dist (R • e₀) 0
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      he₀_norm, mul_one] at hanti
    have hR_le : R ≤ (L₂ : ℝ) * (Metric.ediam (Set.range f)).toReal :=
      hanti.trans (mul_le_mul_of_nonneg_left hdist_le L₂.coe_nonneg)
    dsimp [R] at hR_le
    nlinarith
  have hlower : ∀ ⦃x : EuclideanSpace ℝ (Fin N)⦄, x ∈ Set.range f →
      ∀ ⦃r : ℝ⦄, 0 < r → ENNReal.ofReal r ≤ Metric.ediam (Set.range f) →
      ENNReal.ofReal (C_Γ⁻¹ * r ^ d) ≤ μH[d] (Set.range f ∩ Metric.ball x r) := by
    rintro _ ⟨u, rfl⟩ r hr _
    have hsub : f '' Metric.ball u (r / (L₁ : ℝ)) ⊆ Set.range f ∩ Metric.ball (f u) r := by
      rintro _ ⟨v, hv, rfl⟩
      refine ⟨Set.mem_range_self v, Metric.mem_ball.mpr ?_⟩
      have h1 := hf_lip.dist_le_mul v u
      have h2 : dist v u < r / (L₁ : ℝ) := Metric.mem_ball.mp hv
      calc dist (f v) (f u) ≤ (L₁ : ℝ) * dist v u := h1
        _ < (L₁ : ℝ) * (r / (L₁ : ℝ)) := mul_lt_mul_of_pos_left h2 hL₁
        _ = r := mul_div_cancel₀ r hL₁.ne'
    have hball_meas : μH[d] (Metric.ball u (r / (L₁ : ℝ))) =
        ENNReal.ofReal ((r / (L₁ : ℝ)) ^ d * ω) := by
      rw [hausdorffMeasure_ball_euclidean d u (div_pos hr hL₁), ← hω_eq,
        ← ENNReal.ofReal_mul (by positivity)]
    have hanti_img : μH[d] (Metric.ball u (r / (L₁ : ℝ))) ≤
        (L₂ : ℝ≥0∞) ^ (d : ℝ) * μH[d] (f '' Metric.ball u (r / (L₁ : ℝ))) :=
      hf_anti.le_hausdorffMeasure_image (Nat.cast_nonneg d) _
    have hle_mul : (L₂ : ℝ≥0∞) ^ d * ENNReal.ofReal (C_Γ⁻¹ * r ^ d) ≤
        (L₂ : ℝ≥0∞) ^ d * μH[d] (Set.range f ∩ Metric.ball (f u) r) := by
      have h1 : (L₂ : ℝ≥0∞) ^ d * ENNReal.ofReal (C_Γ⁻¹ * r ^ d) ≤
          μH[d] (Metric.ball u (r / (L₁ : ℝ))) := by
        rw [hball_meas, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow L₂.coe_nonneg,
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hC_ge : (L₂ : ℝ) ^ d * (L₁ : ℝ) ^ d / ω ≤ C_Γ := by
          have := le_max_right ((L₁ : ℝ) ^ d * (L₂ : ℝ) ^ d * ω + 1)
            ((L₂ : ℝ) ^ d * (L₁ : ℝ) ^ d / ω + 1)
          linarith
        have hinv : (L₂ : ℝ) ^ d * C_Γ⁻¹ ≤ ω / (L₁ : ℝ) ^ d := by
          rw [le_div_iff₀ (pow_pos hL₁ d)]
          have h1 : (L₂ : ℝ) ^ d * (L₁ : ℝ) ^ d ≤ C_Γ * ω :=
            (div_le_iff₀ hω_pos).mp hC_ge
          have h2 : (L₂ : ℝ) ^ d * C_Γ⁻¹ * (L₁ : ℝ) ^ d =
              ((L₂ : ℝ) ^ d * (L₁ : ℝ) ^ d) * C_Γ⁻¹ := by ring
          rw [h2, mul_inv_le_iff₀ hC_pos]
          linarith
        rw [div_pow]
        calc (L₂ : ℝ) ^ d * (C_Γ⁻¹ * r ^ d)
            = ((L₂ : ℝ) ^ d * C_Γ⁻¹) * r ^ d := by ring
          _ ≤ (ω / (L₁ : ℝ) ^ d) * r ^ d :=
              mul_le_mul_of_nonneg_right hinv (pow_nonneg hr.le d)
          _ = r ^ d / (L₁ : ℝ) ^ d * ω := by ring
      have hanti' : μH[d] (Metric.ball u (r / (L₁ : ℝ))) ≤
          (L₂ : ℝ≥0∞) ^ d * μH[d] (f '' Metric.ball u (r / (L₁ : ℝ))) := by
        simpa [ENNReal.rpow_natCast] using hanti_img
      exact h1.trans (hanti'.trans (mul_le_mul_right (measure_mono hsub) _))
    have hL₂_ne : (L₂ : ℝ≥0∞) ≠ 0 :=
      ENNReal.coe_ne_zero.mpr (NNReal.coe_ne_zero.mp hL₂.ne')
    exact (ENNReal.mul_le_mul_iff_right (pow_ne_zero d hL₂_ne)
      (ENNReal.pow_ne_top ENNReal.coe_ne_top)).mp hle_mul
  have hupper : ∀ ⦃x : EuclideanSpace ℝ (Fin N)⦄, x ∈ Set.range f →
      ∀ ⦃r : ℝ⦄, 0 < r → ENNReal.ofReal r ≤ Metric.ediam (Set.range f) →
      μH[d] (Set.range f ∩ Metric.ball x r) ≤ ENNReal.ofReal (C_Γ * r ^ d) := by
    rintro _ ⟨u, rfl⟩ r hr _
    have hsub : Set.range f ∩ Metric.ball (f u) r ⊆ f '' Metric.ball u ((L₂ : ℝ) * r) := by
      rintro _ ⟨⟨v, rfl⟩, hv⟩
      refine ⟨v, Metric.mem_ball.mpr ?_, rfl⟩
      exact (hf_anti.le_mul_dist v u).trans_lt
        (mul_lt_mul_of_pos_left (Metric.mem_ball.mp hv) hL₂)
    calc μH[d] (Set.range f ∩ Metric.ball (f u) r)
        ≤ μH[d] (f '' Metric.ball u ((L₂ : ℝ) * r)) := measure_mono hsub
      _ ≤ (L₁ : ℝ≥0∞) ^ (d : ℝ) * μH[d] (Metric.ball u ((L₂ : ℝ) * r)) :=
          hf_lip.hausdorffMeasure_image_le (Nat.cast_nonneg d) _
      _ = ENNReal.ofReal ((L₁ : ℝ) ^ d * (((L₂ : ℝ) * r) ^ d * ω)) := by
          rw [ENNReal.rpow_natCast, hausdorffMeasure_ball_euclidean d u (mul_pos hL₂ hr),
            ← hω_eq, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow L₁.coe_nonneg,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (C_Γ * r ^ d) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hC_ge : (L₁ : ℝ) ^ d * (L₂ : ℝ) ^ d * ω ≤ C_Γ := by
            have := le_max_left ((L₁ : ℝ) ^ d * (L₂ : ℝ) ^ d * ω + 1)
              ((L₂ : ℝ) ^ d * (L₁ : ℝ) ^ d / ω + 1)
            linarith
          rw [mul_pow]
          have hre : (L₁ : ℝ) ^ d * ((L₂ : ℝ) ^ d * r ^ d * ω) =
              ((L₁ : ℝ) ^ d * (L₂ : ℝ) ^ d * ω) * r ^ d := by ring
          rw [hre]
          exact mul_le_mul_of_nonneg_right hC_ge (pow_nonneg hr.le d)
  have hne0 : μH[d] (Set.range f) ≠ 0 := by
    intro h0
    have h1 := hlower (Set.mem_range_self 0) zero_lt_one (by simp [hediam])
    have h2 : μH[d] (Set.range f ∩ Metric.ball (f 0) 1) = 0 :=
      le_antisymm ((measure_mono inter_subset_left).trans_eq h0) bot_le
    rw [h2] at h1
    exact not_lt_of_ge h1 (ENNReal.ofReal_pos.mpr (by positivity))
  exact ⟨⟨hclosed, hne0, hC_pos, hlower, hupper⟩, hediam⟩

/-- Almost-everywhere upper and lower Jacobian bounds for a global bi-Lipschitz map
$f : \mathbb{R}^d \to \mathbb{R}^N$: $L_2^{-d} \le J f(u) \le L_1^d$ a.e. -/
theorem ae_normDet_fderiv_bounds_of_bilipschitz {d N : ℕ} {L₁ L₂ : ℝ≥0}
    (hL₁ : 0 < (L₁ : ℝ)) (hL₂ : 0 < (L₂ : ℝ))
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
    (hf_lip : LipschitzWith L₁ f) (hf_anti : AntilipschitzWith L₂ f) :
    ∀ᵐ u : EuclideanSpace ℝ (Fin d),
      DifferentiableAt ℝ f u ∧
      ((L₂ : ℝ)⁻¹) ^ d ≤ (fderiv ℝ f u).normDet ∧
      (fderiv ℝ f u).normDet ≤ (L₁ : ℝ) ^ d := by
  filter_upwards [hf_lip.ae_differentiableAt] with u hu
  let L := fderiv ℝ f u
  have hL_lip : LipschitzWith L₁ L := by
    refine LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    have hle : ‖L (v₁ - v₂)‖ ≤ (L₁ : ℝ) * ‖v₁ - v₂‖ := by
      have hhas := hu.hasFDerivAt
      have htend : Tendsto (fun t : ℝ ↦ ‖t⁻¹ • (f (u + t • (v₁ - v₂)) - f u)‖)
          (𝓝[>] 0) (𝓝 ‖L (v₁ - v₂)‖) := by
        have h1 : Tendsto (fun t : ℝ ↦ t⁻¹ • (f (u + t • (v₁ - v₂)) - f u))
            (𝓝[>] 0) (𝓝 (L (v₁ - v₂))) := by
          have hhas' : HasFDerivAt f L (u + id (0 : ℝ) • (v₁ - v₂)) := by simpa using hhas
          have hderiv := (hhas'.comp_hasDerivAt (0 : ℝ)
            (((hasDerivAt_id (0 : ℝ)).smul_const (v₁ - v₂)).const_add
              u)).tendsto_slope_zero_right
          simpa [slope_def_module, zero_smul, add_zero, L, one_smul] using hderiv
        exact h1.norm
      refine le_of_tendsto htend (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
      have ht_pos : 0 < t := ht
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
      have hlip := hf_lip.dist_le_mul (u + t • (v₁ - v₂)) u
      rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht_pos.le] at hlip
      calc t⁻¹ * ‖f (u + t • (v₁ - v₂)) - f u‖
          ≤ t⁻¹ * ((L₁ : ℝ) * (t * ‖v₁ - v₂‖)) :=
            mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr ht_pos.le)
        _ = (L₁ : ℝ) * ‖v₁ - v₂‖ := by field_simp [ht_pos.ne']
    exact hle
  have hL_anti : AntilipschitzWith L₂ L := by
    refine AntilipschitzWith.of_le_mul_dist fun v₁ v₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    have hhas := hu.hasFDerivAt
    have htend : Tendsto
        (fun t : ℝ ↦ (L₂ : ℝ) * ‖t⁻¹ • (f (u + t • (v₁ - v₂)) - f u)‖)
        (𝓝[>] 0) (𝓝 ((L₂ : ℝ) * ‖L (v₁ - v₂)‖)) := by
      have h1 : Tendsto (fun t : ℝ ↦ t⁻¹ • (f (u + t • (v₁ - v₂)) - f u))
          (𝓝[>] 0) (𝓝 (L (v₁ - v₂))) := by
        have hhas' : HasFDerivAt f L (u + id (0 : ℝ) • (v₁ - v₂)) := by simpa using hhas
        have hderiv := (hhas'.comp_hasDerivAt (0 : ℝ)
          (((hasDerivAt_id (0 : ℝ)).smul_const (v₁ - v₂)).const_add
            u)).tendsto_slope_zero_right
        simpa [slope_def_module, zero_smul, add_zero, L, one_smul] using hderiv
      exact tendsto_const_nhds.mul h1.norm
    refine ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
    have ht_pos : 0 < t := ht
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
    have hanti := hf_anti.le_mul_dist (u + t • (v₁ - v₂)) u
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht_pos.le] at hanti
    calc ‖v₁ - v₂‖ = t⁻¹ * (t * ‖v₁ - v₂‖) := by field_simp [ht_pos.ne']
      _ ≤ t⁻¹ * ((L₂ : ℝ) * ‖f (u + t • (v₁ - v₂)) - f u‖) :=
          mul_le_mul_of_nonneg_left hanti (inv_nonneg.mpr ht_pos.le)
      _ = (L₂ : ℝ) * (t⁻¹ * ‖f (u + t • (v₁ - v₂)) - f u‖) := by ring
  let B := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1
  have hB_pos : μH[d] B ≠ 0 := (hausdorffMeasure_unitBall_pos d).ne'
  have hB_top : μH[d] B ≠ ⊤ := (hausdorffMeasure_unitBall_lt_top d).ne
  have himg := L.toLinearMap.hausdorffMeasure_image B
  rw [finrank_euclideanSpace_fin] at himg
  refine ⟨hu, ?_, ?_⟩
  · have h1 : μH[d] B ≤ (L₂ : ℝ≥0∞) ^ (d : ℝ) * μH[d] (L '' B) :=
      hL_anti.le_hausdorffMeasure_image (Nat.cast_nonneg d) B
    rw [show (L '' B) = (L.toLinearMap '' B) from rfl, himg,
      ENNReal.rpow_natCast, ← mul_assoc] at h1
    have h2 : (1 : ℝ≥0∞) ≤ (L₂ : ℝ≥0∞) ^ d * ENNReal.ofReal L.normDet := by
      have hmul : (1 : ℝ≥0∞) * μH[d] B ≤
          ((L₂ : ℝ≥0∞) ^ d * ENNReal.ofReal L.normDet) * μH[d] B := by
        simpa [one_mul] using h1
      exact (ENNReal.mul_le_mul_iff_left hB_pos hB_top).mp hmul
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_pow L₂.coe_nonneg, ← ENNReal.ofReal_mul (by positivity)] at h2
    have hreal : (1 : ℝ) ≤ (L₂ : ℝ) ^ d * L.normDet :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) L.normDet_nonneg)).mp h2
    rw [inv_pow]
    exact (inv_le_iff_one_le_mul₀' (pow_pos hL₂ d)).mpr hreal
  · have h1 : μH[d] (L '' B) ≤ (L₁ : ℝ≥0∞) ^ (d : ℝ) * μH[d] B :=
      hL_lip.hausdorffMeasure_image_le (Nat.cast_nonneg d) B
    rw [show (L '' B) = (L.toLinearMap '' B) from rfl, himg, ENNReal.rpow_natCast] at h1
    have h2 : ENNReal.ofReal L.normDet ≤ (L₁ : ℝ≥0∞) ^ d :=
      (ENNReal.mul_le_mul_iff_left hB_pos hB_top).mp h1
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow L₁.coe_nonneg] at h2
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2

/-- Weighted lower-Lebesgue Area-formula pullback on the image of a global bi-Lipschitz map
$f : \mathbb{R}^d \to \mathbb{R}^N$, expressed directly against $\mathcal{H}^d$. -/
theorem lintegral_range_bilipschitz_eq {d N : ℕ} {L₁ L₂ : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
    (hf_lip : LipschitzWith L₁ f) (hf_anti : AntilipschitzWith L₂ f)
    (h : EuclideanSpace ℝ (Fin N) → ℝ≥0∞) :
    ∫⁻ y in Set.range f, h y ∂μH[d] =
      ((addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[d] : ℝ≥0) :
        ℝ≥0∞)⁻¹ *
      ∫⁻ u : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (fderiv ℝ f u).normDet * h (f u) := by
  set α : ℝ≥0 := addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[d]
  have hα : (α : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero d
  have harea := hf_lip.lintegral_image_eq_lintegral_normDet_fderiv_mul MeasurableSet.univ
    hf_anti.injective.injOn h
  rw [finrank_euclideanSpace_fin, Set.image_univ, Measure.restrict_univ,
    Measure.euclideanHausdorffMeasure_def, Measure.restrict_smul, lintegral_smul_measure,
    ENNReal.smul_def, smul_eq_mul] at harea
  calc ∫⁻ y in Set.range f, h y ∂μH[d]
      = (α : ℝ≥0∞)⁻¹ * ((α : ℝ≥0∞) * ∫⁻ y in Set.range f, h y ∂μH[d]) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hα ENNReal.coe_ne_top, one_mul]
    _ = (α : ℝ≥0∞)⁻¹ * ∫⁻ u, ENNReal.ofReal (fderiv ℝ f u).normDet * h (f u) := by
        rw [harea]

/-- Weighted Bochner Area-formula pullback on the image of a global bi-Lipschitz map
$f : \mathbb{R}^d \to \mathbb{R}^N$, expressed directly against $\mathcal{H}^d$. -/
theorem integral_range_bilipschitz_eq {d N : ℕ} {L₁ L₂ : ℝ≥0}
    (hL₁ : 0 < (L₁ : ℝ)) (hL₂ : 0 < (L₂ : ℝ))
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
    (hf_lip : LipschitzWith L₁ f) (hf_anti : AntilipschitzWith L₂ f)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : EuclideanSpace ℝ (Fin N) → F) :
    ∫ y in Set.range f, h y ∂μH[d] =
      ((addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d)))
          μH[d] : ℝ≥0) : ℝ)⁻¹ •
      ∫ u : EuclideanSpace ℝ (Fin d), (fderiv ℝ f u).normDet • h (f u) := by
  set α : ℝ≥0 := addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[d]
  have hα_ne : (α : ℝ) ≠ 0 :=
    NNReal.coe_ne_zero.mpr (Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero d)
  let G : Set (EuclideanSpace ℝ (Fin d)) :=
    {u | DifferentiableAt ℝ f u ∧ (fderiv ℝ f u).normDet ≠ 0}
  have hG_meas : MeasurableSet G :=
    TauCeti.measurableSet_setOf_differentiableAt_normDet_ne_zero f
  have hG_ae : G =ᵐ[volume] Set.univ := by
    rw [ae_eq_univ]
    have hae := ae_normDet_fderiv_bounds_of_bilipschitz hL₁ hL₂ hf_lip hf_anti
    have hsub : Gᶜ ⊆ {u | ¬ (DifferentiableAt ℝ f u ∧
        ((L₂ : ℝ)⁻¹) ^ d ≤ (fderiv ℝ f u).normDet ∧
        (fderiv ℝ f u).normDet ≤ (L₁ : ℝ) ^ d)} := by
      intro u hu ⟨hdiff, hlo, _⟩
      exact hu ⟨hdiff, (lt_of_lt_of_le (by positivity) hlo).ne'⟩
    exact measure_mono_null hsub hae
  have hrange_ae : Set.range f =ᵐ[μHE[d]] f '' G := by
    have heq : Set.range f = f '' G ∪ f '' Gᶜ := by
      rw [← Set.image_union, Set.union_compl_self, Set.image_univ]
    rw [heq]
    have hnull : μHE[d] (f '' Gᶜ) = 0 := by
      have h1 := hf_lip.euclideanHausdorffMeasure_image_compl_setOf_regular
      rw [finrank_euclideanSpace_fin] at h1
      exact h1
    exact union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.mpr hnull)
  have harea : ∫ y in f '' G, h y ∂μHE[d] =
      ∫ u in G, (fderiv ℝ f u).normDet • h (f u) := by
    have h1 := TauCeti.integral_image_eq_integral_normDet_fderiv_smul hG_meas
      (fun u hu ↦ hu.1)
      (fun u hu ↦ ((fderiv ℝ f u).toLinearMap.normDet_ne_zero_tfae.out 1 5).mp hu.2)
      hf_anti.injective.injOn h
    rwa [finrank_euclideanSpace_fin] at h1
  have hμHE_eq : ∫ y in Set.range f, h y ∂μHE[d] =
      ∫ u : EuclideanSpace ℝ (Fin d), (fderiv ℝ f u).normDet • h (f u) := by
    rw [setIntegral_congr_set hrange_ae, harea, setIntegral_congr_set hG_ae,
      Measure.restrict_univ]
  have hsmul : ∫ y in Set.range f, h y ∂μHE[d] =
      (α : ℝ) • ∫ y in Set.range f, h y ∂μH[d] := by
    rw [Measure.euclideanHausdorffMeasure_def, Measure.restrict_smul,
      integral_smul_nnreal_measure]
    rfl
  rw [← hμHE_eq, hsmul, inv_smul_smul₀ hα_ne]

end OrthogonalEmbeddingAndAreaFormula

end MeasureTheory
