module

public import PaperLib.Analysis.Quasiconformal.SphericalPModulus
public import PaperLib.Analysis.Quasiconformal.CondenserIsoperimetry
public import PaperLib.Analysis.Quasiconformal.QuasiconformalMap

import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Ring $Q$-Homeomorphisms, Salimov's Integral Criterion, and Ball-Volume Lower Bounds

Theory of ring $Q$-homeomorphisms with respect to the $p$-modulus ($p > 1$) in $\mathbb{R}^n$
($n \ge 2$), following V. I. Ryazanov and E. A. Sevost'yanov (*Equicontinuous classes of ring
$Q$-homeomorphisms*, Siberian Math. J. 48(6), 2007), O. Martio, V. Ryazanov, U. Srebro, and
E. Yakubov (*Moduli in Modern Mapping Theory*, Springer, 2009), R. R. Salimov (*Estimation of the
measure of the image of the ball*, Siberian Math. J. 53(4), 2012), and R. Salimov and B. Klishchuk
(*An extremal problem for the volume functional*, Matematychni Studii 50(1), 2018).

## Main declarations

- `MeasureTheory.sphericalMean`, `MeasureTheory.sphericalMean_def`,
  `MeasureTheory.sphericalMean_of_pos`, `MeasureTheory.sphericalMean_of_nonpos`,
  `MeasureTheory.sphericalMean_zero`, `MeasureTheory.sphericalMean_const`,
  `MeasureTheory.sphericalMean_mono`, `MeasureTheory.sphericalMean_le_of_ae_le`,
  `MeasureTheory.sphericalMean_congr_ae`, `MeasureTheory.Measurable.sphericalMean`,
  `MeasureTheory.setLIntegral_sphericalRing_mul_radial`.
- `MeasureTheory.closedBall_subset_of_lt_infEdist`,
  `MeasureTheory.infDist_frontier_pos_of_ne_univ`,
  `MeasureTheory.isOpen_image_of_continuousOn_of_injOn`, `MeasureTheory.closure_image_ball_eq`,
  `MeasureTheory.frontier_image_ball_eq`,
  `MeasureTheory.conformalPModulusExt_connectingCurves_image_domain_eq_ring`.
- `MeasureTheory.IsRingQHomeomorphismAt`, `MeasureTheory.isRingQHomeomorphismAt_def`,
  `MeasureTheory.isRingQHomeomorphismAt_iff`, `MeasureTheory.IsRingQHomeomorphismAt.congr`,
  `MeasureTheory.IsRingQHomeomorphismAt.restrict_open`,
  `MeasureTheory.isRingQHomeomorphismAt_of_continuousOn_injOn`,
  `MeasureTheory.isRingQHomeomorphismAt_id_one`,
  `MeasureTheory.isRingQHomeomorphismAt_id_unitBall_plane`,
  `MeasureTheory.not_isRingQHomeomorphismAt_id_zero_unitBall_plane`.
- `MeasureTheory.isRingQHomeomorphismAt_iff_modulus_le`,
  `MeasureTheory.isRingQHomeomorphismAt_iff_modulus_le_of_frontier_nonempty`,
  `MeasureTheory.isRingQHomeomorphismAt_iff_modulus_le_of_ne_univ`.
- `MeasureTheory.measure_real_image_ball_ge_of_isRingQHomeomorphismAt`,
  `MeasureTheory.measure_image_ball_ge_of_isRingQHomeomorphismAt`,
  `MeasureTheory.measure_real_image_ball_ge_of_isRingQHomeomorphismAt_of_isBounded`,
  `MeasureTheory.measure_image_ball_ge_of_isRingQHomeomorphismAt_of_isBounded`.
-/

@[expose] public section

open Set Filter
open PaperLib.MeasureTheory
open scoped ENNReal Topology

namespace MeasureTheory

section SphericalMean

/-- Spherical surface mean
$q_{x_0}(r) = (\omega_{n-1} r^{n-1})^{-1} \int_{S(x_0, r)} Q \, d\mathcal{H}^{n-1}$
for $r > 0$, and $0$ for $r \le 0$. -/
noncomputable def sphericalMean {n : ℕ} (Q : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) : ℝ≥0∞ :=
  if 0 < r then
    (∫⁻ x in Metric.sphere x₀ r, Q x ∂μHE[n - 1]) / ENNReal.ofReal (unitSphereArea n * r ^ (n - 1))
  else 0

/-- Definitional equation for `MeasureTheory.sphericalMean`. -/
lemma sphericalMean_def {n : ℕ} (Q : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    sphericalMean Q x₀ r =
      if 0 < r then
        (∫⁻ x in Metric.sphere x₀ r, Q x ∂μHE[n - 1]) /
          ENNReal.ofReal (unitSphereArea n * r ^ (n - 1))
      else 0 := rfl

/-- Evaluation of `MeasureTheory.sphericalMean` at positive radius $r > 0$. -/
theorem sphericalMean_of_pos {n : ℕ} (Q : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    sphericalMean Q x₀ r = (∫⁻ x in Metric.sphere x₀ r, Q x ∂μHE[n - 1]) /
      ENNReal.ofReal (unitSphereArea n * r ^ (n - 1)) := by simp [sphericalMean_def, hr]

/-- At nonpositive radius $r \le 0$, `MeasureTheory.sphericalMean` vanishes. -/
theorem sphericalMean_of_nonpos {n : ℕ} (Q : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : r ≤ 0) :
    sphericalMean Q x₀ r = 0 := by simp [sphericalMean_def, hr]

/-- The spherical mean of the zero weight function vanishes everywhere. -/
@[simp, grind =]
theorem sphericalMean_zero {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    sphericalMean 0 x₀ r = 0 := by
  by_cases hr : 0 < r
  · simp [sphericalMean_of_pos, hr]
  · simp [sphericalMean_of_nonpos, not_lt.mp hr]

/-- The spherical mean of a constant weight $c \in [0, \infty]$ over $S(x_0, r)$ ($n \ge 1$,
$r > 0$) equals $c$. -/
theorem sphericalMean_const {n : ℕ} (hn : 0 < n) (c : ℝ≥0∞)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    sphericalMean (fun _ ↦ c) x₀ r = c := by
  rw [sphericalMean_of_pos _ x₀ hr, lintegral_const, Measure.restrict_apply_univ,
    euclideanHausdorffMeasure_sphere_eq_unitSphereArea hn x₀ hr]
  exact ENNReal.mul_div_cancel_right
    (ENNReal.ofReal_pos.mpr (mul_pos (unitSphereArea_pos hn) (pow_pos hr _))).ne'
    ENNReal.ofReal_ne_top

/-- Pointwise monotonicity of `MeasureTheory.sphericalMean` in the weight function. -/
theorem sphericalMean_mono {n : ℕ} {Q₁ Q₂ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hQ : Q₁ ≤ Q₂) (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    sphericalMean Q₁ x₀ r ≤ sphericalMean Q₂ x₀ r := by
  by_cases hr : 0 < r
  · rw [sphericalMean_of_pos _ x₀ hr, sphericalMean_of_pos _ x₀ hr]
    exact ENNReal.div_le_div_right (lintegral_mono hQ) _
  · rw [sphericalMean_of_nonpos _ x₀ (not_lt.mp hr), sphericalMean_of_nonpos _ x₀ (not_lt.mp hr)]

/-- If $Q_1 \le Q_2$ almost everywhere on $D$ and $S(x_0, r) \subseteq D$, then
$q_{Q_1, x_0}(r) \le q_{Q_2, x_0}(r)$ for Lebesgue-almost every $r \in \mathbb{R}$. -/
theorem sphericalMean_le_of_ae_le {n : ℕ} {Q₁ Q₂ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : MeasurableSet D)
    (hQ : Q₁ ≤ᵐ[volume.restrict D] Q₂) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ r : ℝ, Metric.sphere x₀ r ⊆ D → sphericalMean Q₁ x₀ r ≤ sphericalMean Q₂ x₀ r := by
  have hN : volume (D ∩ {x | ¬ Q₁ x ≤ Q₂ x}) = 0 := by
    have h1 : volume.restrict D {x | ¬ Q₁ x ≤ Q₂ x} = 0 := hQ
    rwa [Measure.restrict_apply' hD, inter_comm] at h1
  filter_upwards [TauCeti.ae_euclideanHausdorffMeasure_inter_sphere_eq_zero x₀ hN] with r hr hsph
  rw [finrank_euclideanSpace_fin] at hr
  by_cases hr_pos : 0 < r
  · rw [sphericalMean_of_pos _ x₀ hr_pos, sphericalMean_of_pos _ x₀ hr_pos]
    refine ENNReal.div_le_div_right (lintegral_mono_ae ?_) _
    rw [ae_iff, Measure.restrict_apply' Metric.isClosed_sphere.measurableSet]
    have hsub : {x | ¬ Q₁ x ≤ Q₂ x} ∩ Metric.sphere x₀ r ⊆
        (D ∩ {x | ¬ Q₁ x ≤ Q₂ x}) ∩ Metric.sphere x₀ r := fun x hx ↦ ⟨⟨hsph hx.2, hx.1⟩, hx.2⟩
    exact le_antisymm ((measure_mono hsub).trans_eq hr) (by simp)
  · rw [sphericalMean_of_nonpos _ x₀ (not_lt.mp hr_pos),
      sphericalMean_of_nonpos _ x₀ (not_lt.mp hr_pos)]

/-- If $Q_1 = Q_2$ almost everywhere on $D$, then $q_{Q_1, x_0}(r) = q_{Q_2, x_0}(r)$ for
almost every $r \in \mathbb{R}$ with $S(x_0, r) \subseteq D$. -/
theorem sphericalMean_congr_ae {n : ℕ} {Q₁ Q₂ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : MeasurableSet D)
    (hQ : Q₁ =ᵐ[volume.restrict D] Q₂) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ r : ℝ, Metric.sphere x₀ r ⊆ D → sphericalMean Q₁ x₀ r = sphericalMean Q₂ x₀ r := by
  filter_upwards [sphericalMean_le_of_ae_le hD hQ.le x₀,
    sphericalMean_le_of_ae_le hD hQ.symm.le x₀] with r h₁ h₂ hs using le_antisymm (h₁ hs) (h₂ hs)

private lemma sphericalMean_ae_eq_mk_on_Ioo {n : ℕ}
    {Q : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : MeasurableSet D) (hQ : AEMeasurable Q (volume.restrict D))
    (x₀ : EuclideanSpace ℝ (Fin n)) {r₁ r₂ : ℝ} (hring : Metric.sphericalRing r₁ r₂ x₀ ⊆ D) :
    sphericalMean (hQ.mk Q) x₀ =ᵐ[volume.restrict (Ioo r₁ r₂)] sphericalMean Q x₀ := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae (sphericalMean_congr_ae hD hQ.ae_eq_mk.symm x₀)] with r hr_mem himp
  refine himp fun x hx ↦ hring ?_
  rw [Metric.mem_sphere, dist_eq_norm] at hx
  rw [Metric.mem_sphericalRing_iff, dist_eq_norm, hx]; exact hr_mem

/-- For a Borel measurable weight $Q : \mathbb{R}^n \to [0, \infty]$, the spherical mean
$r \mapsto q_{x_0}(r)$ is Borel measurable on $\mathbb{R}$. -/
theorem Measurable.sphericalMean {n : ℕ} {Q : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hQ : Measurable Q) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Measurable (MeasureTheory.sphericalMean Q x₀) := by
  by_cases hn0 : n = 0
  · subst hn0
    have heq0 : MeasureTheory.sphericalMean Q x₀ = 0 := by
      ext r; by_cases hr : 0 < r
      · have hemp : Metric.sphere x₀ r = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦
          hr.ne (by simpa [Subsingleton.elim x x₀] using Metric.mem_sphere.mp hx)
        simp [sphericalMean_of_pos Q x₀ hr, hemp]
      · exact sphericalMean_of_nonpos Q x₀ (not_lt.mp hr)
    rw [heq0]; exact measurable_const
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    let μS : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
    have : IsFiniteMeasure μS := ⟨by
      change (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ < ⊤
      rw [toSphere_volume_univ_eq_unitSphereArea]; exact ENNReal.ofReal_lt_top⟩
    have hcomp : Measurable (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        Q (x₀ + p.1 • (p.2 : EuclideanSpace ℝ (Fin n)))) :=
      hQ.comp (continuous_const.add
        (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))).measurable
    have hsurf : Measurable (sphericalSurfaceLIntegral Q x₀) :=
      Measurable.ite measurableSet_Ioi
        ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const (n - 1))).mul
          hcomp.lintegral_prod_right') measurable_const
    have hden : Measurable (fun r : ℝ ↦ ENNReal.ofReal (unitSphereArea n * r ^ (n - 1))) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.pow_const (n - 1)))
    have heq : (fun r : ℝ ↦ if 0 < r then sphericalSurfaceLIntegral Q x₀ r /
        ENNReal.ofReal (unitSphereArea n * r ^ (n - 1)) else 0) =
        MeasureTheory.sphericalMean Q x₀ := by
      ext r; by_cases hr : 0 < r
      · simp only [hr, ↓reduceIte, sphericalMean_of_pos Q x₀ hr,
          sphericalSurfaceLIntegral_eq_setLIntegral_euclideanHausdorffMeasure hn Q x₀ hr]
      · simp [hr, sphericalMean_of_nonpos Q x₀ (not_lt.mp hr)]
    rw [← heq]; exact Measurable.ite measurableSet_Ioi (hsurf.div hden) measurable_const

/-- Polar coarea identity on a concentric spherical ring $R(r_1, r_2, x_0) \subseteq D$ ($n \ge 1$,
$0 \le r_1$): for a.e. measurable $Q$ on $D$ and a.e. measurable $\Phi$ on $(r_1, r_2)$,
$\int_{R(r_1, r_2, x_0)} Q(x) \Phi(\|x - x_0\|) \, dm(x) =
\omega_{n - 1} \int_{(r_1, r_2)} r^{n - 1} q_{x_0}(r) \Phi(r) \, dr$. -/
theorem setLIntegral_sphericalRing_mul_radial {n : ℕ} (hn : 0 < n)
    {Q : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : MeasurableSet D) (hQ : AEMeasurable Q (volume.restrict D))
    (x₀ : EuclideanSpace ℝ (Fin n)) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (hring : Metric.sphericalRing r₁ r₂ x₀ ⊆ D)
    {Φ : ℝ → ℝ≥0∞} (hΦ : AEMeasurable Φ (volume.restrict (Ioo r₁ r₂))) :
    ∫⁻ x in Metric.sphericalRing r₁ r₂ x₀, Q x * Φ ‖x - x₀‖ =
      ENNReal.ofReal (unitSphereArea n) *
        ∫⁻ r in Ioo r₁ r₂, ENNReal.ofReal (r ^ (n - 1)) * sphericalMean Q x₀ r * Φ r := by
  let A := Metric.sphericalRing r₁ r₂ x₀
  have hA : MeasurableSet A := (Metric.isOpen_sphericalRing r₁ r₂ x₀).measurableSet
  set Q' := hQ.mk Q; set Φ' := hΦ.mk Φ
  have hQ'_meas : Measurable Q' := hQ.measurable_mk
  have hΦ'_meas : Measurable Φ' := hΦ.measurable_mk
  have hΦ'_ae : Φ =ᵐ[volume.restrict (Ioo r₁ r₂)] Φ' := hΦ.ae_eq_mk
  have hQ'_ae_A : Q =ᵐ[volume.restrict A] Q' :=
    ae_mono (Measure.restrict_mono hring le_rfl) hQ.ae_eq_mk
  obtain ⟨N, hN_sub, hN_meas, hN_vol⟩ := exists_measurable_superset_of_null
    (show volume (Ioo r₁ r₂ ∩ {r | Φ r ≠ Φ' r}) = 0 by
      have h1 : volume.restrict (Ioo r₁ r₂) {r | Φ r ≠ Φ' r} = 0 := hΦ'_ae
      rwa [Measure.restrict_apply' measurableSet_Ioo, inter_comm] at h1)
  have hΦ'_ae_A : (fun x ↦ Φ ‖x - x₀‖) =ᵐ[volume.restrict A] fun x ↦ Φ' ‖x - x₀‖ := by
    rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' hA]
    refine le_antisymm ?_ (by simp)
    have hsub_N : {x | Φ ‖x - x₀‖ ≠ Φ' ‖x - x₀‖} ∩ A ⊆ A ∩ {x | ‖x - x₀‖ ∈ N} := fun x ⟨hne, hxA⟩ ↦
      ⟨hxA, hN_sub ⟨by simpa [A, Metric.mem_sphericalRing_iff, dist_eq_norm] using hxA, hne⟩⟩
    have hzero : (fun r ↦ ENNReal.ofReal (r ^ (n - 1)) * N.indicator 1 r) =ᵐ[
        volume.restrict (Ioo r₁ r₂)] fun _ ↦ 0 := by
      rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_Ioo]
      exact le_antisymm
        ((measure_mono fun r hr ↦ by by_contra hrN; simp [hrN] at hr).trans_eq hN_vol) (by simp)
    have hmeas_AN : MeasurableSet (A ∩ {x : EuclideanSpace ℝ (Fin n) | ‖x - x₀‖ ∈ N}) :=
      hA.inter (hN_meas.preimage (continuous_id.sub continuous_const).norm.measurable)
    calc
      volume ({x | Φ ‖x - x₀‖ ≠ Φ' ‖x - x₀‖} ∩ A)
        ≤ volume (A ∩ {x | ‖x - x₀‖ ∈ N}) := measure_mono hsub_N
      _ = ∫⁻ x in A, N.indicator 1 ‖x - x₀‖ := by
          rw [← lintegral_indicator_one hmeas_AN, ← lintegral_indicator hA]
          refine lintegral_congr fun x ↦ ?_
          by_cases hxA : x ∈ A
          · by_cases hxN : ‖x - x₀‖ ∈ N <;> simp [hxA, hxN]
          · simp [hxA]
      _ = ENNReal.ofReal (unitSphereArea n) *
            ∫⁻ r in Ioo r₁ r₂, ENNReal.ofReal (r ^ (n - 1)) * N.indicator 1 r :=
          setLIntegral_sphericalRing_radial hn x₀ hr₁ r₂ (measurable_one.indicator hN_meas)
      _ = 0 := by rw [lintegral_congr_ae hzero, lintegral_zero, mul_zero]
  have hLHS : ∫⁻ x in A, Q x * Φ ‖x - x₀‖ = ∫⁻ x in A, Q' x * Φ' ‖x - x₀‖ :=
    lintegral_congr_ae (hQ'_ae_A.mul hΦ'_ae_A)
  have hmeas_prod : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ Q' x * Φ' ‖x - x₀‖) :=
    hQ'_meas.mul (hΦ'_meas.comp (continuous_id.sub continuous_const).norm.measurable)
  rw [hLHS,
    setLIntegral_sphericalRing_eq_lintegral_sphericalSurfaceLIntegral hn x₀ hr₁ r₂ hmeas_prod,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    sphericalMean_ae_eq_mk_on_Ioo hD hQ x₀ hring, hΦ'_ae] with r hr_mem hmean_r hΦ_r
  have hr_pos : 0 < r := hr₁.trans_lt hr_mem.1
  have harea_pos : 0 < unitSphereArea n * r ^ (n - 1) :=
    mul_pos (unitSphereArea_pos hn) (pow_pos hr_pos _)
  rw [sphericalSurfaceLIntegral_eq_setLIntegral_euclideanHausdorffMeasure hn _ x₀ hr_pos]
  have hcongr : EqOn (fun x : EuclideanSpace ℝ (Fin n) ↦ Q' x * Φ' ‖x - x₀‖)
      (fun x ↦ Q' x * Φ' r) (Metric.sphere x₀ r) := fun x hx ↦ by
    dsimp; rw [Metric.mem_sphere, dist_eq_norm] at hx; rw [hx]
  rw [setLIntegral_congr_fun Metric.isClosed_sphere.measurableSet hcongr,
    lintegral_mul_const (Φ' r) hQ'_meas]
  rw [sphericalMean_of_pos Q' x₀ hr_pos] at hmean_r
  have hmul_div : ((∫⁻ x in Metric.sphere x₀ r, Q' x ∂μHE[n - 1]) /
      ENNReal.ofReal (unitSphereArea n * r ^ (n - 1))) *
      ENNReal.ofReal (unitSphereArea n * r ^ (n - 1)) =
      ∫⁻ x in Metric.sphere x₀ r, Q' x ∂μHE[n - 1] :=
    ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr harea_pos).ne' ENNReal.ofReal_ne_top
  rw [← hmul_div, hmean_r, ENNReal.ofReal_mul (unitSphereArea_nonneg n), hΦ_r]; ac_rfl

end SphericalMean

section TopologicalBridges

/-- If $D$ is open, $x_0 \in D$, and $\mathrm{edist}(x_0, \partial D) > r$, then
$\overline{B(x_0, r)} \subseteq D$. -/
theorem closedBall_subset_of_lt_infEdist {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (hD : IsOpen D) {x₀ : E} (hx₀ : x₀ ∈ D) {r : ℝ}
    (hr : ENNReal.ofReal r < Metric.infEDist x₀ (frontier D)) :
    Metric.closedBall x₀ r ⊆ D := by
  by_contra hnot
  obtain ⟨y, hyB, _⟩ := not_subset.mp hnot
  have hsub : Metric.closedBall x₀ r ⊆ D ∪ (closure D)ᶜ := fun z hzB ↦ by
    by_cases hzD : z ∈ D
    · exact Or.inl hzD
    · refine Or.inr fun hz_cl ↦ not_lt_of_ge ((Metric.infEDist_le_edist_of_mem
        (⟨hz_cl, by rwa [hD.interior_eq]⟩ : z ∈ frontier D)).trans ?_) hr
      rw [edist_dist, dist_comm]; exact ENNReal.ofReal_le_ofReal (Metric.mem_closedBall.mp hzB)
  have hnonempty_D : (Metric.closedBall x₀ r ∩ D).Nonempty :=
    ⟨x₀, Metric.mem_closedBall_self (dist_nonneg.trans (Metric.mem_closedBall.mp hyB)), hx₀⟩
  have hnonempty_compl : (Metric.closedBall x₀ r ∩ (closure D)ᶜ).Nonempty :=
    ⟨y, hyB, fun hy_cl ↦ not_lt_of_ge ((Metric.infEDist_le_edist_of_mem
      (⟨hy_cl, by rwa [hD.interior_eq]⟩ : y ∈ frontier D)).trans (by
        rw [edist_dist, dist_comm]; exact ENNReal.ofReal_le_ofReal (Metric.mem_closedBall.mp hyB)))
      hr⟩
  obtain ⟨z, _, hz1, hz2⟩ := (convex_closedBall x₀ r).isPreconnected D (closure D)ᶜ
    hD isClosed_closure.isOpen_compl hsub hnonempty_D hnonempty_compl
  exact hz2 (subset_closure hz1)

/-- For a nonempty proper open subset $D \subsetneq E$ of a connected metric space, the
frontier $\partial D$ is nonempty and $\mathrm{dist}(x_0, \partial D) > 0$ for every $x_0 \in D$. -/
theorem infDist_frontier_pos_of_ne_univ {E : Type*} [PseudoMetricSpace E] [ConnectedSpace E]
    {D : Set E} (hD : IsOpen D) {x₀ : E} (hx₀ : x₀ ∈ D) (hD_ne : D ≠ univ) :
    (frontier D).Nonempty ∧ 0 < Metric.infDist x₀ (frontier D) := by
  have hfr_ne : (frontier D).Nonempty := by
    rw [nonempty_iff_ne_empty]; intro hemp
    have hcl_eq : closure D = D := by
      have : frontier D = closure D \ D := by rw [frontier, hD.interior_eq]
      rw [hemp] at this; exact subset_antisymm (sdiff_eq_empty.mp this.symm) subset_closure
    rcases isClopen_iff.mp ⟨hcl_eq ▸ isClosed_closure, hD⟩ with rfl | rfl
    · exact notMem_empty x₀ hx₀
    · exact hD_ne rfl
  refine ⟨hfr_ne, ?_⟩
  rw [← Metric.infDist_pos_iff_notMem_closure hfr_ne, isClosed_frontier.closure_eq]
  exact fun hx₀_fr ↦ hx₀_fr.2 (by rwa [hD.interior_eq])

private lemma ne_univ_of_isBounded {n : ℕ} (hn : 1 ≤ n)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD_bdd : Bornology.IsBounded D) : D ≠ univ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by simpa [finrank_euclideanSpace_fin] using Nat.pos_of_ne_zero (by omega))
  intro hD_univ
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball (0 : EuclideanSpace ℝ (Fin n))).mp
    (hD_univ ▸ hD_bdd)
  obtain ⟨ω, hω⟩ := (NormedSpace.sphere_nonempty (E := EuclideanSpace ℝ (Fin n))
    (x := 0) (r := 1)).mpr zero_le_one
  have hmem := hR (mem_univ ((max R 1) • (ω : EuclideanSpace ℝ (Fin n))))
  rw [Metric.mem_ball, dist_zero_right, norm_smul, mem_sphere_zero_iff_norm.mp hω, mul_one,
    Real.norm_of_nonneg (le_trans zero_le_one (le_max_right R 1))] at hmem
  linarith [le_max_left R 1]

private lemma infEDist_frontier_ball {n : ℕ} (hn : 1 ≤ n) (x₀ : EuclideanSpace ℝ (Fin n))
    {r : ℝ} (hr0 : 0 < r) :
    Metric.infEDist x₀ (frontier (Metric.ball x₀ r)) = ENNReal.ofReal r := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by simpa [finrank_euclideanSpace_fin] using Nat.pos_of_ne_zero (by omega))
  rw [frontier_ball x₀ hr0.ne']
  refine le_antisymm ?_ (Metric.le_infEDist.mpr fun y hy ↦ by
    rw [edist_dist, dist_comm, Metric.mem_sphere.mp hy])
  obtain ⟨ω, hω⟩ := (NormedSpace.sphere_nonempty (E := EuclideanSpace ℝ (Fin n))
    (x := x₀) (r := r)).mpr hr0.le
  have hle := Metric.infEDist_le_edist_of_mem (x := x₀) hω
  rwa [edist_dist, dist_comm, Metric.mem_sphere.mp hω] at hle

private lemma ofReal_lt_infEDist_iff_lt_infDist {E : Type*} [PseudoMetricSpace E]
    {s : Set E} (hs : s.Nonempty) (x₀ : E) {r : ℝ} (hr0 : 0 ≤ r) :
    ENNReal.ofReal r < Metric.infEDist x₀ s ↔ r < Metric.infDist x₀ s := by
  have hne : Metric.infEDist x₀ s ≠ ⊤ := Metric.infEDist_ne_top hs
  rw [Metric.infDist]
  exact ⟨fun h ↦ (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr0).mp
      (h.trans_eq (ENNReal.ofReal_toReal hne).symm),
    fun h ↦ ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr0).mpr h).trans_eq
      (ENNReal.ofReal_toReal hne)⟩

/-- Brouwer invariance of domain on $\mathbb{R}^n$: a continuous injective map on an open subset
$U \subseteq \mathbb{R}^n$ maps $U$ onto an open subset of $\mathbb{R}^n$. -/
theorem isOpen_image_of_continuousOn_of_injOn {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hf : ContinuousOn f U)
    (hinj : Set.InjOn f U) : IsOpen (f '' U) :=
  hU.image_of_continuousOn_of_injOn
    (E := EuclideanSpace ℝ (Fin n)) (F := EuclideanSpace ℝ (Fin n)) hf hinj rfl

private lemma continuousOn_invFunOn_of_isOpen {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hf : ContinuousOn f U)
    (hinj : Set.InjOn f U) : ContinuousOn (Function.invFunOn f U) (f '' U) := by
  rw [continuousOn_open_iff (isOpen_image_of_continuousOn_of_injOn hU hf hinj)]
  intro s hs
  have heq : f '' U ∩ Function.invFunOn f U ⁻¹' s = f '' (U ∩ s) := by
    ext y; refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, hxU, rfl⟩, hxs⟩; exact ⟨x, ⟨hxU, by rwa [← hinj.leftInvOn_invFunOn hxU]⟩, rfl⟩
    · rintro ⟨x, ⟨hxU, hxs⟩, rfl⟩
      refine ⟨⟨x, hxU, rfl⟩, ?_⟩
      change Function.invFunOn f U (f x) ∈ s; rwa [hinj.leftInvOn_invFunOn hxU]
  rw [heq]
  exact isOpen_image_of_continuousOn_of_injOn (hU.inter hs) (hf.mono inter_subset_left)
    (hinj.mono inter_subset_left)

/-- For $n \ge 1$, $r > 0$, and $f$ continuous on $\overline{B(x_0, r)} \subseteq \mathbb{R}^n$,
$\overline{f(B(x_0, r))} = f(\overline{B(x_0, r)})$. -/
theorem closure_image_ball_eq {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (Metric.closedBall x₀ r)) :
    closure (f '' Metric.ball x₀ r) = f '' Metric.closedBall x₀ r := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by simpa [finrank_euclideanSpace_fin] using Nat.pos_of_ne_zero (by omega))
  refine subset_antisymm
    (((isCompact_closedBall x₀ r).image_of_continuousOn hf).isClosed.closure_subset_iff.mpr
      (image_mono Metric.ball_subset_closedBall)) ?_
  rw [← closure_ball x₀ hr.ne'] at hf ⊢; exact hf.image_closure

/-- For $n \ge 1$, $r > 0$, and $f$ continuous and injective on a neighborhood $D$ of
$\overline{B(x_0, r)} \subseteq \mathbb{R}^n$, $\partial(f(B(x_0, r))) = f(S(x_0, r))$. -/
theorem frontier_image_ball_eq {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hf : ContinuousOn f D)
    (hinj : Set.InjOn f D) (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall x₀ r ⊆ D) :
    frontier (f '' Metric.ball x₀ r) = f '' Metric.sphere x₀ r := by
  have hopen : IsOpen (f '' Metric.ball x₀ r) :=
    isOpen_image_of_continuousOn_of_injOn Metric.isOpen_ball
      (hf.mono (Metric.ball_subset_closedBall.trans hball))
      (hinj.mono (Metric.ball_subset_closedBall.trans hball))
  rw [frontier, hopen.interior_eq, closure_image_ball_eq hn x₀ hr (hf.mono hball),
    ← Metric.closedBall_sdiff_ball]
  ext y; refine ⟨?_, ?_⟩
  · rintro ⟨⟨x, hxC, rfl⟩, hyB⟩; exact ⟨x, ⟨hxC, fun hxB ↦ hyB ⟨x, hxB, rfl⟩⟩, rfl⟩
  · rintro ⟨x, ⟨hxC, hxB⟩, rfl⟩
    exact ⟨⟨x, hxC, rfl⟩, fun ⟨z, hzB, hzx⟩ ↦
      hxB ((hinj (hball hxC) (hball (Metric.ball_subset_closedBall hzB)) hzx.symm) ▸ hzB)⟩

/-- Modulus localization in the image domain: for a homeomorphic image $f(D)$ of $D \subseteq
\mathbb{R}^n$ ($n \ge 1$) and $0 < r_1 < r_2$ with $\overline{B(x_0, r_2)} \subseteq D$,
$M_p(\Delta(f(S(x_0, r_1)), f(S(x_0, r_2)), f(D))) =
M_p(\Delta(f(S(x_0, r_1)), f(S(x_0, r_2)), f(R(r_1, r_2, x_0))))$. -/
theorem conformalPModulusExt_connectingCurves_image_domain_eq_ring {n : ℕ} (hn : 1 ≤ n) (p : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hf : ContinuousOn f D)
    (hinj : Set.InjOn f D) (hinv : ContinuousOn (Function.invFunOn f D) (f '' D))
    (x₀ : EuclideanSpace ℝ (Fin n)) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (hball : Metric.closedBall x₀ r₂ ⊆ D) :
    conformalPModulusExt n p
        (Metric.connectingCurves (f '' Metric.sphere x₀ r₁)
          (f '' Metric.sphere x₀ r₂) (f '' D)) =
      conformalPModulusExt n p
        (Metric.connectingCurves (f '' Metric.sphere x₀ r₁)
          (f '' Metric.sphere x₀ r₂) (f '' Metric.sphericalRing r₁ r₂ x₀)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by simpa [finrank_euclideanSpace_fin] using Nat.pos_of_ne_zero (by omega))
  have hring_sub : Metric.sphericalRing r₁ r₂ x₀ ⊆ D := fun x hx ↦ by
    rw [Metric.sphericalRing_eq_ball_diff_closedBall] at hx
    exact hball (Metric.ball_subset_closedBall hx.1)
  refine le_antisymm (conformalPModulusExt_le_of_minorized p ?_) (conformalPModulusExt_mono p
    (Metric.connectingCurves_mono Subset.rfl Subset.rfl (image_mono hring_sub)))
  rw [Metric.curveFamilyMinorized_iff]
  intro γ hγ
  rcases Metric.mem_connectingCurves_iff.mp hγ with ⟨hγ_cont, hγ0, hγ1, hγ_mid⟩
  have hγ_maps : MapsTo γ (Icc 0 1) (f '' D) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · exact image_mono ((Metric.sphere_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall hr.le)).trans hball) hγ0
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · exact image_mono (Metric.sphere_subset_closedBall.trans hball) hγ1
      · exact hγ_mid t ⟨ht0, ht1⟩
  let α : ℝ → EuclideanSpace ℝ (Fin n) := Function.invFunOn f D ∘ γ
  have hα_maps : MapsTo α (Icc 0 1) D := fun t ht ↦ by
    obtain ⟨x, hxD, hxy⟩ := hγ_maps ht; dsimp [α]; rwa [← hxy, hinj.leftInvOn_invFunOn hxD]
  have hfg_γ : ∀ t ∈ Icc (0 : ℝ) 1, f (α t) = γ t := fun t ht ↦ by
    obtain ⟨x, hxD, hxy⟩ := hγ_maps ht; dsimp [α]; rw [← hxy, hinj.leftInvOn_invFunOn hxD]
  have hα0 : α 0 ∈ Metric.sphere x₀ r₁ := by
    obtain ⟨x, hxS, hxy⟩ := hγ0
    dsimp [α]; rwa [← hxy, hinj.leftInvOn_invFunOn
      (hball (Metric.closedBall_subset_closedBall hr.le (Metric.sphere_subset_closedBall hxS)))]
  have hα1 : α 1 ∈ Metric.sphere x₀ r₂ := by
    obtain ⟨x, hxS, hxy⟩ := hγ1
    dsimp [α]; rwa [← hxy, hinj.leftInvOn_invFunOn (hball (Metric.sphere_subset_closedBall hxS))]
  have hα_conn : α ∈ Metric.connectingCurves (Metric.sphere x₀ r₁) (Metric.sphere x₀ r₂) D :=
    Metric.mem_connectingCurves_iff.mpr
      ⟨hinv.comp hγ_cont hγ_maps, hα0, hα1, fun t ht ↦ hα_maps (Ioo_subset_Icc_self ht)⟩
  have hfr_B2 : frontier (Metric.ball x₀ r₂) = Metric.sphere x₀ r₂ :=
    frontier_ball x₀ (hr₁.trans hr).ne'
  have hfr_B1c : frontier (Metric.closedBall x₀ r₁)ᶜ = Metric.sphere x₀ r₁ := by
    rw [frontier_compl, frontier_closedBall x₀ hr₁.ne']
  have hmin1 : Metric.CurveFamilyMinorized
      (Metric.connectingCurves (Metric.sphere x₀ r₁) (Metric.sphere x₀ r₂) D)
      (Metric.connectingCurves (Metric.sphere x₀ r₁) (Metric.sphere x₀ r₂)
        (Metric.ball x₀ r₂ ∩ D)) := by
    rw [← hfr_B2]
    refine Metric.curveFamilyMinorized_connectingCurves_exit Metric.isOpen_ball
      (fun x hx ↦ by rw [Metric.mem_sphere] at hx; rw [Metric.mem_ball, hx]; exact hr) ?_
    rw [hfr_B2, disjoint_left]
    intro x hxS hxB; rw [Metric.mem_sphere] at hxS; rw [Metric.mem_ball, hxS] at hxB
    exact lt_irrefl r₂ hxB
  have hmin2 : Metric.CurveFamilyMinorized
      (Metric.connectingCurves (Metric.sphere x₀ r₁) (Metric.sphere x₀ r₂)
        (Metric.ball x₀ r₂ ∩ D))
      (Metric.connectingCurves (Metric.sphere x₀ r₁) (Metric.sphere x₀ r₂)
        ((Metric.closedBall x₀ r₁)ᶜ ∩ (Metric.ball x₀ r₂ ∩ D))) := by
    rw [← hfr_B1c]
    refine Metric.curveFamilyMinorized_connectingCurves_entrance
      Metric.isClosed_closedBall.isOpen_compl ?_
      (fun x hxS ↦ by rw [Metric.mem_sphere] at hxS; rw [mem_compl_iff, Metric.mem_closedBall, hxS]
                      exact not_le_of_gt hr)
    rw [hfr_B1c, disjoint_left]
    intro x hxS hxC; rw [Metric.mem_sphere] at hxS; exact hxC (Metric.mem_closedBall.mpr hxS.le)
  obtain ⟨a, ha, b, hb, hsub_mem⟩ :=
    (Metric.curveFamilyMinorized_iff.mp (hmin1.trans hmin2)) α hα_conn
  refine ⟨a, ha, b, hb, ?_⟩
  rcases Metric.mem_connectingCurves_iff.mp hsub_mem with ⟨hsub_cont, hsub0, hsub1, hsub_mid⟩
  have hline_maps : ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap a b t ∈ Icc (0 : ℝ) 1 := fun t ht ↦ by
    rw [AffineMap.lineMap_apply_module]; simp only [smul_eq_mul]
    exact ⟨by nlinarith [ha.1, hb.1, ht.1, ht.2], by nlinarith [ha.2, hb.2, ht.1, ht.2]⟩
  have heq_on : EqOn (Metric.affineSubcurve γ a b) (f ∘ Metric.affineSubcurve α a b) (Icc 0 1) :=
    fun t ht ↦ (hfg_γ (AffineMap.lineMap a b t) (hline_maps t ht)).symm
  have hsub_maps_D : MapsTo (Metric.affineSubcurve α a b) (Icc 0 1) D := fun t ht ↦
    hα_maps (hline_maps t ht)
  rw [Metric.mem_connectingCurves_iff]
  refine ⟨(hf.comp hsub_cont hsub_maps_D).congr heq_on, ?_, ?_, ?_⟩
  · rw [heq_on (left_mem_Icc.mpr zero_le_one)]; exact ⟨Metric.affineSubcurve α a b 0, hsub0, rfl⟩
  · rw [heq_on (right_mem_Icc.mpr zero_le_one)]; exact ⟨Metric.affineSubcurve α a b 1, hsub1, rfl⟩
  · intro t ht; rw [heq_on (Ioo_subset_Icc_self ht)]
    exact ⟨Metric.affineSubcurve α a b t, by
      rw [Metric.sphericalRing_eq_ball_diff_closedBall]
      exact ⟨(hsub_mid t ht).2.1, (hsub_mid t ht).1⟩, rfl⟩

end TopologicalBridges

section RingQHomeomorphismPredicate

/-- A homeomorphism $f : D \to f(D) \subseteq \mathbb{R}^n$ is a **ring $Q$-homeomorphism with
respect to the $p$-modulus** at $x_0 \in D$ if $D$ is a domain (open and connected), $Q$ is
a.e. measurable on $D$, and for every concentric ring $R(r_1, r_2, x_0)$ with
$0 < r_1 < r_2 < \mathrm{edist}(x_0, \partial D)$ and every a.e. measurable radial weight
$\eta : (r_1, r_2) \to [0, \infty]$ with $\int_{r_1}^{r_2} \eta(r)\,dr = 1$,
$M_p(\Delta(f(S(x_0, r_1)), f(S(x_0, r_2)), f(D))) \le
\int_{R(r_1, r_2, x_0)} Q(x)\,\eta(\|x - x_0\|)^p \, dm(x)$. -/
def IsRingQHomeomorphismAt {n : ℕ} (p : ℝ) (Q : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (D : Set (EuclideanSpace ℝ (Fin n))) (x₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsOpen D ∧ IsConnected D ∧ x₀ ∈ D ∧ AEMeasurable Q (volume.restrict D) ∧
    ContinuousOn f D ∧ Set.InjOn f D ∧ ContinuousOn (Function.invFunOn f D) (f '' D) ∧
    ∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ < r₂ → ENNReal.ofReal r₂ < Metric.infEDist x₀ (frontier D) →
      ∀ η : ℝ → ℝ≥0∞, AEMeasurable η (volume.restrict (Ioo r₁ r₂)) → (∫⁻ r in Ioo r₁ r₂, η r = 1) →
        conformalPModulusExt n p (Metric.connectingCurves (f '' Metric.sphere x₀ r₁)
            (f '' Metric.sphere x₀ r₂) (f '' D)) ≤
          ∫⁻ x in Metric.sphericalRing r₁ r₂ x₀, Q x * (η ‖x - x₀‖) ^ p

/-- Definitional equation for `MeasureTheory.IsRingQHomeomorphismAt`. -/
lemma isRingQHomeomorphismAt_def {n : ℕ} (p : ℝ) (Q : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (D : Set (EuclideanSpace ℝ (Fin n))) (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsRingQHomeomorphismAt p Q f D x₀ =
      (IsOpen D ∧ IsConnected D ∧ x₀ ∈ D ∧ AEMeasurable Q (volume.restrict D) ∧
        ContinuousOn f D ∧ Set.InjOn f D ∧ ContinuousOn (Function.invFunOn f D) (f '' D) ∧
        ∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ < r₂ → ENNReal.ofReal r₂ < Metric.infEDist x₀ (frontier D) →
          ∀ η : ℝ → ℝ≥0∞, AEMeasurable η (volume.restrict (Ioo r₁ r₂)) →
            (∫⁻ r in Ioo r₁ r₂, η r = 1) →
            conformalPModulusExt n p (Metric.connectingCurves (f '' Metric.sphere x₀ r₁)
                (f '' Metric.sphere x₀ r₂) (f '' D)) ≤
              ∫⁻ x in Metric.sphericalRing r₁ r₂ x₀, Q x * (η ‖x - x₀‖) ^ p) := rfl

/-- Expanded equivalence for `MeasureTheory.IsRingQHomeomorphismAt`. -/
@[simp, grind =]
theorem isRingQHomeomorphismAt_iff {n : ℕ} {p : ℝ} {Q : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)} :
    IsRingQHomeomorphismAt p Q f D x₀ ↔
      IsOpen D ∧ IsConnected D ∧ x₀ ∈ D ∧ AEMeasurable Q (volume.restrict D) ∧
        ContinuousOn f D ∧ Set.InjOn f D ∧ ContinuousOn (Function.invFunOn f D) (f '' D) ∧
        ∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ < r₂ → ENNReal.ofReal r₂ < Metric.infEDist x₀ (frontier D) →
          ∀ η : ℝ → ℝ≥0∞, AEMeasurable η (volume.restrict (Ioo r₁ r₂)) →
            (∫⁻ r in Ioo r₁ r₂, η r = 1) →
            conformalPModulusExt n p (Metric.connectingCurves (f '' Metric.sphere x₀ r₁)
                (f '' Metric.sphere x₀ r₂) (f '' D)) ≤
              ∫⁻ x in Metric.sphericalRing r₁ r₂ x₀, Q x * (η ‖x - x₀‖) ^ p := Iff.rfl

/-- Constructor for `MeasureTheory.IsRingQHomeomorphismAt` on $\mathbb{R}^n$ deriving continuity
of the inverse map automatically from Brouwer's invariance of domain. -/
theorem isRingQHomeomorphismAt_of_continuousOn_injOn {n : ℕ} {p : ℝ}
    {Q : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hD_open : IsOpen D) (hD_conn : IsConnected D) (hx₀ : x₀ ∈ D)
    (hQ : AEMeasurable Q (volume.restrict D)) (hf : ContinuousOn f D) (hinj : Set.InjOn f D)
    (hmod : ∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ < r₂ →
      ENNReal.ofReal r₂ < Metric.infEDist x₀ (frontier D) →
      ∀ η : ℝ → ℝ≥0∞, AEMeasurable η (volume.restrict (Ioo r₁ r₂)) →
        (∫⁻ r in Ioo r₁ r₂, η r = 1) →
        conformalPModulusExt n p (Metric.connectingCurves (f '' Metric.sphere x₀ r₁)
            (f '' Metric.sphere x₀ r₂) (f '' D)) ≤
          ∫⁻ x in Metric.sphericalRing r₁ r₂ x₀, Q x * (η ‖x - x₀‖) ^ p) :
    IsRingQHomeomorphismAt p Q f D x₀ :=
  ⟨hD_open, hD_conn, hx₀, hQ, hf, hinj, continuousOn_invFunOn_of_isOpen hD_open hf hinj, hmod⟩

/-- Congruence of `MeasureTheory.IsRingQHomeomorphismAt` under equality of maps on $D$. -/
theorem IsRingQHomeomorphismAt.congr {n : ℕ} {p : ℝ} {Q : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hfg : EqOn f g D) (hf : IsRingQHomeomorphismAt p Q f D x₀) :
    IsRingQHomeomorphismAt p Q g D x₀ := by
  rcases hf with ⟨hD_open, hD_conn, hx₀, hQ, hcf, hinjf, _, hmod⟩
  refine isRingQHomeomorphismAt_of_continuousOn_injOn hD_open hD_conn hx₀ hQ
    (hcf.congr hfg.symm) (hinjf.congr hfg) fun hr₁ hr hr₂ η hη hη1 ↦ ?_
  have hball : Metric.closedBall x₀ _ ⊆ D := closedBall_subset_of_lt_infEdist hD_open hx₀ hr₂
  rw [(hfg.mono ((Metric.sphere_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall hr.le)).trans hball)).image_eq.symm,
    (hfg.mono (Metric.sphere_subset_closedBall.trans hball)).image_eq.symm, hfg.image_eq.symm]
  exact hmod hr₁ hr hr₂ η hη hη1

/-- Restriction of a ring $Q$-homeomorphism at $x_0 \in D$ to a smaller connected open
neighborhood $D' \subseteq D$ containing $x_0$. -/
theorem IsRingQHomeomorphismAt.restrict_open {n : ℕ} {p : ℝ}
    {Q : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D D' : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hf : IsRingQHomeomorphismAt p Q f D x₀) (hsub : D' ⊆ D)
    (hD'_open : IsOpen D') (hD'_conn : IsConnected D') (hx₀' : x₀ ∈ D') :
    IsRingQHomeomorphismAt p Q f D' x₀ := by
  rcases hf with ⟨hD_open, _, _, hQ, hcf, hinjf, _, hmod⟩
  refine isRingQHomeomorphismAt_of_continuousOn_injOn hD'_open hD'_conn hx₀'
    (hQ.mono_set hsub) (hcf.mono hsub) (hinjf.mono hsub) fun {r₁ r₂} hr₁ hr hr₂' η hη hη1 ↦ ?_
  have hr₂ : ENNReal.ofReal r₂ < Metric.infEDist x₀ (frontier D) := by
    obtain ⟨c, hr₂c, hc⟩ := exists_between hr₂'
    have hc_ne : c ≠ ⊤ := ne_top_of_lt hc
    have hball₃ : Metric.closedBall x₀ c.toReal ⊆ D :=
      (closedBall_subset_of_lt_infEdist hD'_open hx₀'
        (by rwa [ENNReal.ofReal_toReal hc_ne])).trans hsub
    refine hr₂c.trans_le (Metric.le_infEDist.mpr fun z hz_fr ↦ ?_)
    have hz_notB : z ∉ Metric.closedBall x₀ c.toReal :=
      fun hzB ↦ hz_fr.2 (by rw [hD_open.interior_eq]; exact hball₃ hzB)
    rw [Metric.mem_closedBall, dist_comm, not_le] at hz_notB
    rw [edist_dist, ← ENNReal.ofReal_toReal hc_ne]; exact ENNReal.ofReal_le_ofReal hz_notB.le
  exact (conformalPModulusExt_mono p (Metric.connectingCurves_mono Subset.rfl Subset.rfl
    (image_mono hsub))).trans (hmod hr₁ hr hr₂ η hη hη1)

end RingQHomeomorphismPredicate

section SalimovCriterion

/-- **Salimov's integral criterion for ring $Q$-homeomorphisms** (R. R. Salimov, *Estimation of
the measure of the image of the ball*, Siberian Math. J. 53(4), 2012): for $n \ge 2$, $p > 1$,
and a homeomorphism $f : D \to f(D) \subseteq \mathbb{R}^n$ on a domain $D \ni x_0$ with
$q_{x_0}(r) < \infty$ for Lebesgue-almost every $0 < r < \mathrm{edist}(x_0, \partial D)$, $f$
is a ring $Q$-homeomorphism at $x_0$ with respect to the $p$-modulus if and only if
$M_p(\Delta(f(S(x_0, r_1)), f(S(x_0, r_2)), f(R(r_1, r_2, x_0)))) \le
\omega_{n-1} (\int_{r_1}^{r_2} r^{-(n-1)/(p-1)} q_{x_0}(r)^{-1/(p-1)} \, dr)^{-(p-1)}$
for every $0 < r_1 < r_2 < \mathrm{edist}(x_0, \partial D)$. -/
theorem isRingQHomeomorphismAt_iff_modulus_le {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p)
    {Q : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hD_open : IsOpen D) (hD_conn : IsConnected D) (hx₀ : x₀ ∈ D)
    (hQ : AEMeasurable Q (volume.restrict D)) (hf : ContinuousOn f D) (hinj : Set.InjOn f D)
    (hq_fin : ∀ᵐ r ∂volume.restrict
      {r : ℝ | 0 < r ∧ ENNReal.ofReal r < Metric.infEDist x₀ (frontier D)},
      sphericalMean Q x₀ r ≠ ⊤) :
    IsRingQHomeomorphismAt p Q f D x₀ ↔
      ∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ < r₂ → ENNReal.ofReal r₂ < Metric.infEDist x₀ (frontier D) →
        conformalPModulusExt n p (Metric.connectingCurves (f '' Metric.sphere x₀ r₁)
            (f '' Metric.sphere x₀ r₂) (f '' Metric.sphericalRing r₁ r₂ x₀)) ≤
          ENNReal.ofReal (unitSphereArea n) / (∫⁻ r in Ioo r₁ r₂,
            ENNReal.ofReal (r ^ (-((n - 1 : ℝ) / (p - 1)))) *
              sphericalMean Q x₀ r ^ (-(1 / (p - 1)))) ^ (p - 1) := by
  have hn1 : 1 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hinv : ContinuousOn (Function.invFunOn f D) (f '' D) :=
    continuousOn_invFunOn_of_isOpen hD_open hf hinj
  set Q' : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := hQ.mk Q
  have hQ'_meas : Measurable Q' := hQ.measurable_mk
  have hmeanQ'_meas : Measurable (sphericalMean Q' x₀) := Measurable.sphericalMean hQ'_meas x₀
  constructor
  · rintro ⟨_, _, _, _, _, _, _, hf_mod⟩ r₁ r₂ hr₁ hr hr₂
    have hball : Metric.closedBall x₀ r₂ ⊆ D := closedBall_subset_of_lt_infEdist hD_open hx₀ hr₂
    have hring_sub : Metric.sphericalRing r₁ r₂ x₀ ⊆ D := fun x hx ↦ by
      rw [Metric.sphericalRing_eq_ball_diff_closedBall] at hx
      exact hball (Metric.ball_subset_closedBall hx.1)
    have hsub_dom : Ioo r₁ r₂ ⊆
        {r : ℝ | 0 < r ∧ ENNReal.ofReal r < Metric.infEDist x₀ (frontier D)} := fun r hm ↦
      ⟨hr₁.trans hm.1,
        ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (hr₁.trans hm.1).le).mpr hm.2).trans hr₂⟩
    have hq_fin_Ioo : ∀ᵐ r ∂volume.restrict (Ioo r₁ r₂), sphericalMean Q x₀ r ≠ ⊤ :=
      ae_mono (Measure.restrict_mono hsub_dom le_rfl) hq_fin
    have hmean_ae := sphericalMean_ae_eq_mk_on_Ioo hD_open.measurableSet hQ x₀ hring_sub
    let g : ℝ → ℝ≥0∞ := fun r ↦
      ENNReal.ofReal (r ^ (-((n - 1 : ℝ) / (p - 1)))) * sphericalMean Q' x₀ r ^ (-(1 / (p - 1)))
    have hg_meas : Measurable g :=
      (ENNReal.measurable_ofReal.comp (measurable_id.pow_const (-((n - 1 : ℝ) / (p - 1))))).mul
        (hmeanQ'_meas.pow_const (-(1 / (p - 1))))
    have hg_pos_ae : ∀ᵐ r ∂volume.restrict (Ioo r₁ r₂), 0 < g r := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hmean_ae, hq_fin_Ioo] with
        r hr_mem hmean_r hq_ne
      have h1 : 0 < ENNReal.ofReal (r ^ (-((n - 1 : ℝ) / (p - 1)))) :=
        ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (hr₁.trans hr_mem.1) _)
      have hq'_ne : sphericalMean Q' x₀ r ≠ ⊤ := hmean_r ▸ hq_ne
      have h2 : 0 < sphericalMean Q' x₀ r ^ (-(1 / (p - 1))) := by
        by_cases hq0 : sphericalMean Q' x₀ r = 0
        · rw [hq0, ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr (one_div_pos.mpr hp1_pos))]
          exact ENNReal.zero_lt_top
        · rw [← ENNReal.ofReal_toReal hq'_ne,
            ENNReal.ofReal_rpow_of_pos (ENNReal.toReal_pos hq0 hq'_ne)]
          exact ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (ENNReal.toReal_pos hq0 hq'_ne) _)
      exact ENNReal.mul_pos h1.ne' h2.ne'
    let gk : ℕ → ℝ → ℝ≥0∞ := fun k r ↦ min (g r) ((k : ℝ≥0∞) + 1)
    have hgk_meas : ∀ k : ℕ, Measurable (gk k) := fun k ↦ hg_meas.min measurable_const
    let Ik : ℕ → ℝ≥0∞ := fun k ↦ ∫⁻ r in Ioo r₁ r₂, gk k r
    have hvol_pos : 0 < volume (Ioo r₁ r₂) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hr)
    have hIk_pos : ∀ k : ℕ, 0 < Ik k := fun k ↦ by
      rw [pos_iff_ne_zero]; intro h0
      have hfalse : ∀ᵐ r ∂volume.restrict (Ioo r₁ r₂), False := by
        filter_upwards [hg_pos_ae, (lintegral_eq_zero_iff (hgk_meas k)).mp h0] with r hgr h0r
        have hpos_k : 0 < gk k r := lt_min hgr (by positivity)
        rw [h0r] at hpos_k; exact lt_irrefl 0 hpos_k
      rw [ae_iff] at hfalse
      exact hvol_pos.ne' (by rw [← Measure.restrict_apply_univ]; simpa using hfalse)
    have hIk_lt_top : ∀ k : ℕ, Ik k < ⊤ := fun k ↦
      calc Ik k ≤ ∫⁻ _ in Ioo r₁ r₂, ((k : ℝ≥0∞) + 1) :=
            setLIntegral_mono measurable_const fun r _ ↦ min_le_right _ _
        _ = ((k : ℝ≥0∞) + 1) * volume (Ioo r₁ r₂) := by
            rw [lintegral_const, Measure.restrict_apply_univ]
        _ < ⊤ := ENNReal.mul_lt_top (by finiteness)
            (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
    let M := conformalPModulusExt n p (Metric.connectingCurves (f '' Metric.sphere x₀ r₁)
      (f '' Metric.sphere x₀ r₂) (f '' Metric.sphericalRing r₁ r₂ x₀))
    have hM_Ik : ∀ k : ℕ, M * Ik k ^ (p - 1) ≤ ENNReal.ofReal (unitSphereArea n) := fun k ↦ by
      let ηk : ℝ → ℝ≥0∞ := fun r ↦ (Ik k)⁻¹ * gk k r
      have hηk_meas : Measurable ηk := measurable_const.mul (hgk_meas k)
      have hηk_int : ∫⁻ r in Ioo r₁ r₂, ηk r = 1 := by
        rw [lintegral_const_mul _ (hgk_meas k)]
        exact ENNReal.inv_mul_cancel (hIk_pos k).ne' (hIk_lt_top k).ne
      have hstep1 : M ≤ ∫⁻ x in Metric.sphericalRing r₁ r₂ x₀, Q x * (ηk ‖x - x₀‖) ^ p := by
        dsimp [M]
        rw [← conformalPModulusExt_connectingCurves_image_domain_eq_ring hn1 p hf hinj hinv
          x₀ hr₁ hr hball]
        exact hf_mod hr₁ hr hr₂ ηk hηk_meas.aemeasurable hηk_int
      rw [setLIntegral_sphericalRing_mul_radial hn0 hD_open.measurableSet hQ x₀ hr₁.le
        hring_sub (hηk_meas.pow_const p).aemeasurable] at hstep1
      have hpt : (fun r ↦ ENNReal.ofReal (r ^ (n - 1)) * sphericalMean Q x₀ r * (ηk r) ^ p) =ᵐ[
          volume.restrict (Ioo r₁ r₂)] fun r ↦ ((Ik k)⁻¹) ^ p *
            (ENNReal.ofReal (r ^ (n - 1)) * sphericalMean Q' x₀ r * (gk k r) ^ p) := by
        filter_upwards [hmean_ae] with r hmean_r
        dsimp [ηk]; rw [← hmean_r, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]; ac_rfl
      have hstep2 : (∫⁻ r in Ioo r₁ r₂,
          ENNReal.ofReal (r ^ (n - 1)) * sphericalMean Q x₀ r * (ηk r) ^ p) ≤
          ((Ik k)⁻¹) ^ p * Ik k := by
        have hmeas_inner : Measurable (fun r : ℝ ↦
            ENNReal.ofReal (r ^ (n - 1)) * sphericalMean Q' x₀ r * (gk k r) ^ p) :=
          ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const (n - 1))).mul
            hmeanQ'_meas).mul ((hgk_meas k).pow_const p)
        rw [lintegral_congr_ae hpt, lintegral_const_mul _ hmeas_inner]
        refine mul_le_mul_right (lintegral_mono_ae ?_) _
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hmean_ae, hq_fin_Ioo] with
          r hr_mem hmean_r hq_ne
        have hr_pos : 0 < r := hr₁.trans hr_mem.1
        set q := sphericalMean Q' x₀ r
        have hq_ne_top : q ≠ ⊤ := hmean_r ▸ hq_ne
        by_cases hq0 : q = 0
        · simp [hq0]
        · set qr := q.toReal
          have hqr_pos : 0 < qr := ENNReal.toReal_pos hq0 hq_ne_top
          have hq_eq : q = ENNReal.ofReal qr := (ENNReal.ofReal_toReal hq_ne_top).symm
          have hg_eq : g r = ENNReal.ofReal
              (r ^ (-((n - 1 : ℝ) / (p - 1))) * qr ^ (-(1 / (p - 1)))) := by
            change ENNReal.ofReal (r ^ (-((n - 1 : ℝ) / (p - 1)))) * q ^ (-(1 / (p - 1))) = _
            rw [hq_eq, ENNReal.ofReal_rpow_of_pos hqr_pos,
              ← ENNReal.ofReal_mul (Real.rpow_nonneg hr_pos.le _)]
          have hgr_pos : 0 < g r := by
            rw [hg_eq]; exact ENNReal.ofReal_pos.mpr
              (mul_pos (Real.rpow_pos_of_pos hr_pos _) (Real.rpow_pos_of_pos hqr_pos _))
          have hgk_pos : 0 < gk k r := lt_min hgr_pos (by positivity)
          have hgk_ne_top : gk k r ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) (min_le_right _ _)
          have hgk_pow : (gk k r) ^ p = (gk k r) ^ (p - 1) * gk k r := by
            conv_lhs => rw [show p = (p - 1) + 1 by ring]
            rw [ENNReal.rpow_add _ _ hgk_pos.ne' hgk_ne_top, ENNReal.rpow_one]
          have hcancel : ENNReal.ofReal (r ^ (n - 1)) * q * (g r) ^ (p - 1) = 1 := by
            rw [hq_eq, hg_eq, ENNReal.ofReal_rpow_of_pos
                (mul_pos (Real.rpow_pos_of_pos hr_pos _) (Real.rpow_pos_of_pos hqr_pos _)),
              ← ENNReal.ofReal_mul (pow_nonneg hr_pos.le _),
              ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hr_pos.le _) hqr_pos.le),
              Real.mul_rpow (Real.rpow_nonneg hr_pos.le _) (Real.rpow_nonneg hqr_pos.le _),
              ← Real.rpow_mul hr_pos.le, ← Real.rpow_mul hqr_pos.le,
              show -((n - 1 : ℝ) / (p - 1)) * (p - 1) = -((n - 1 : ℕ) : ℝ) by
                rw [Nat.cast_sub hn1, Nat.cast_one]; field_simp [hp1_pos.ne'],
              show -(1 / (p - 1)) * (p - 1) = (-1 : ℝ) by field_simp [hp1_pos.ne'],
              Real.rpow_neg hr_pos.le, Real.rpow_natCast, Real.rpow_neg_one,
              show r ^ (n - 1) * qr * ((r ^ (n - 1))⁻¹ * qr⁻¹) = 1 by
                field_simp [pow_ne_zero (n - 1) hr_pos.ne', hqr_pos.ne'], ENNReal.ofReal_one]
          calc ENNReal.ofReal (r ^ (n - 1)) * q * (gk k r) ^ p
              = (ENNReal.ofReal (r ^ (n - 1)) * q * (gk k r) ^ (p - 1)) * gk k r := by
                rw [hgk_pow]; ring
            _ ≤ (ENNReal.ofReal (r ^ (n - 1)) * q * (g r) ^ (p - 1)) * gk k r :=
                mul_le_mul_left (mul_le_mul_right
                  (ENNReal.rpow_le_rpow (min_le_left _ _) hp1_pos.le) _) _
            _ = gk k r := by rw [hcancel, one_mul]
      have hIk_pow : ((Ik k)⁻¹) ^ p * Ik k * Ik k ^ (p - 1) = 1 := by
        rw [ENNReal.inv_rpow, mul_assoc]
        conv_lhs => rhs; lhs; rw [← ENNReal.rpow_one (Ik k)]
        rw [← ENNReal.rpow_add 1 (p - 1) (hIk_pos k).ne' (hIk_lt_top k).ne,
          show 1 + (p - 1) = p by ring]
        exact ENNReal.inv_mul_cancel (ENNReal.rpow_pos (hIk_pos k) (hIk_lt_top k).ne).ne'
          (ENNReal.rpow_ne_top_of_nonneg hp0.le (hIk_lt_top k).ne)
      calc M * Ik k ^ (p - 1)
          ≤ ENNReal.ofReal (unitSphereArea n) * (((Ik k)⁻¹) ^ p * Ik k) * Ik k ^ (p - 1) :=
            mul_le_mul_left (hstep1.trans (mul_le_mul_right hstep2 _)) _
        _ = ENNReal.ofReal (unitSphereArea n) * (((Ik k)⁻¹) ^ p * Ik k * Ik k ^ (p - 1)) := by ring
        _ = ENNReal.ofReal (unitSphereArea n) := by rw [hIk_pow, mul_one]
    have hsup_gk : ∀ r : ℝ, ⨆ k : ℕ, gk k r = g r := fun r ↦ by
      refine le_antisymm (iSup_le fun k ↦ min_le_left _ _) ?_
      by_cases hg_top : g r = ⊤
      · rw [hg_top, top_le_iff]
        have hsup_nat : (⨆ k : ℕ, ((k : ℝ≥0∞) + 1)) = ⊤ :=
          ENNReal.eq_top_of_forall_nnreal_le fun c ↦ by
            obtain ⟨k, hk⟩ := exists_nat_ge c
            exact le_iSup_of_le k ((ENNReal.coe_le_coe.mpr hk).trans (by simp))
        simpa [gk, hg_top] using hsup_nat
      · obtain ⟨k, hk⟩ := exists_nat_ge (g r).toReal
        refine le_iSup_of_le k (le_min le_rfl ?_)
        rw [← ENNReal.ofReal_toReal hg_top]
        exact ((ENNReal.ofReal_natCast k ▸ ENNReal.ofReal_le_ofReal hk) :
          ENNReal.ofReal (g r).toReal ≤ k).trans le_self_add
    have hmono_gk : Monotone gk := fun a b hab r ↦
      min_le_min le_rfl (add_le_add_left (Nat.cast_le.mpr hab) 1)
    have hsup_Ik : (⨆ k : ℕ, Ik k) = ∫⁻ r in Ioo r₁ r₂, g r := by
      dsimp [Ik]; rw [← lintegral_iSup hgk_meas hmono_gk]; congr 1; ext r; exact hsup_gk r
    have hI_eq : (∫⁻ r in Ioo r₁ r₂, g r) = ∫⁻ r in Ioo r₁ r₂,
        ENNReal.ofReal (r ^ (-((n - 1 : ℝ) / (p - 1)))) * sphericalMean Q x₀ r ^ (-(1 / (p - 1))) :=
      lintegral_congr_ae (by filter_upwards [hmean_ae] with r hmean_r; dsimp [g]; rw [hmean_r])
    set I := ∫⁻ r in Ioo r₁ r₂,
      ENNReal.ofReal (r ^ (-((n - 1 : ℝ) / (p - 1)))) * sphericalMean Q x₀ r ^ (-(1 / (p - 1)))
    have hM_I : M * I ^ (p - 1) ≤ ENNReal.ofReal (unitSphereArea n) := by
      rw [← hI_eq, ← hsup_Ik]
      have hsup_pow : (⨆ k : ℕ, Ik k) ^ (p - 1) = ⨆ k : ℕ, Ik k ^ (p - 1) := by
        refine le_antisymm ?_ (iSup_le fun k ↦ ENNReal.rpow_le_rpow (le_iSup Ik k) hp1_pos.le)
        by_cases hsup_top : (⨆ k : ℕ, Ik k) = ⊤
        · rw [hsup_top, ENNReal.top_rpow_of_pos hp1_pos, top_le_iff]
          refine ENNReal.eq_top_of_forall_nnreal_le fun c ↦ ?_
          have hgt : (c : ℝ≥0∞) ^ (1 / (p - 1)) < ⨆ k : ℕ, Ik k := by
            rw [hsup_top]; exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.coe_ne_top
          obtain ⟨k, hk⟩ := lt_iSup_iff.mp hgt
          refine le_iSup_of_le k ?_
          have hpow := ENNReal.rpow_le_rpow hk.le hp1_pos.le
          rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp1_pos.ne', ENNReal.rpow_one] at hpow
        · exact le_of_tendsto' ((ENNReal.continuous_rpow_const.tendsto _).comp
            (tendsto_atTop_iSup fun a b hab ↦
              setLIntegral_mono (hgk_meas b) fun r _ ↦ hmono_gk hab r))
            fun k ↦ le_iSup (fun k ↦ Ik k ^ (p - 1)) k
      rw [hsup_pow, ENNReal.mul_iSup]; exact iSup_le hM_Ik
    by_cases hI_top : I = ⊤
    · rw [hI_top, ENNReal.top_rpow_of_pos hp1_pos, ENNReal.div_top]
      have hM0 : M = 0 := by
        by_contra hM_ne
        have htop_le : (⊤ : ℝ≥0∞) ≤ ENNReal.ofReal (unitSphereArea n) := by
          have := hM_I
          rw [hI_top, ENNReal.top_rpow_of_pos hp1_pos, ENNReal.mul_top hM_ne] at this; exact this
        exact not_lt_of_ge htop_le ENNReal.ofReal_lt_top
      change M ≤ 0; rw [hM0]
    · have hI_pos : 0 < I := by
        rw [← hI_eq, ← hsup_Ik]; exact lt_of_lt_of_le (hIk_pos 0) (le_iSup Ik 0)
      rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.rpow_pos hI_pos hI_top).ne')
        (Or.inl (ENNReal.rpow_ne_top_of_nonneg hp1_pos.le hI_top))]
      exact hM_I
  · intro hmod
    refine isRingQHomeomorphismAt_of_continuousOn_injOn hD_open hD_conn hx₀ hQ hf hinj
      fun {r₁ r₂} hr₁ hr hr₂ η hη hη1 ↦ ?_
    have hball : Metric.closedBall x₀ r₂ ⊆ D := closedBall_subset_of_lt_infEdist hD_open hx₀ hr₂
    have hring_sub : Metric.sphericalRing r₁ r₂ x₀ ⊆ D := fun x hx ↦ by
      rw [Metric.sphericalRing_eq_ball_diff_closedBall] at hx
      exact hball (Metric.ball_subset_closedBall hx.1)
    rw [conformalPModulusExt_connectingCurves_image_domain_eq_ring hn1 p hf hinj hinv
      x₀ hr₁ hr hball, setLIntegral_sphericalRing_mul_radial hn0 hD_open.measurableSet hQ x₀
      hr₁.le hring_sub (hη.pow_const p)]
    refine (hmod hr₁ hr hr₂).trans ?_
    set I := ∫⁻ r in Ioo r₁ r₂,
      ENNReal.ofReal (r ^ (-((n - 1 : ℝ) / (p - 1)))) * sphericalMean Q x₀ r ^ (-(1 / (p - 1)))
    set J := ∫⁻ r in Ioo r₁ r₂, ENNReal.ofReal (r ^ (n - 1)) * sphericalMean Q x₀ r * (η r) ^ p
    by_cases hI_top : I = ⊤
    · rw [hI_top, ENNReal.top_rpow_of_pos hp1_pos, ENNReal.div_top]; exact bot_le
    · have hsub_dom : Ioo r₁ r₂ ⊆
          {r : ℝ | 0 < r ∧ ENNReal.ofReal r < Metric.infEDist x₀ (frontier D)} := fun r hm ↦
        ⟨hr₁.trans hm.1,
          ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (hr₁.trans hm.1).le).mpr hm.2).trans hr₂⟩
      have hq_fin_Ioo : ∀ᵐ r ∂volume.restrict (Ioo r₁ r₂), sphericalMean Q x₀ r ≠ ⊤ :=
        ae_mono (Measure.restrict_mono hsub_dom le_rfl) hq_fin
      have hmean_ae := sphericalMean_ae_eq_mk_on_Ioo hD_open.measurableSet hQ x₀ hring_sub
      have hq_pos_ae : ∀ᵐ r ∂volume.restrict (Ioo r₁ r₂), 0 < sphericalMean Q x₀ r := by
        have hfin_int : ∀ᵐ r ∂volume.restrict (Ioo r₁ r₂),
            ENNReal.ofReal (r ^ (-((n - 1 : ℝ) / (p - 1)))) *
              sphericalMean Q' x₀ r ^ (-(1 / (p - 1))) < ⊤ :=
          ae_lt_top ((ENNReal.measurable_ofReal.comp
            (measurable_id.pow_const (-((n - 1 : ℝ) / (p - 1))))).mul
            (hmeanQ'_meas.pow_const (-(1 / (p - 1))))) (by
              rwa [lintegral_congr_ae (by filter_upwards [hmean_ae] with r hmean_r; rw [hmean_r])])
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hmean_ae, hfin_int] with
          r hr_mem hmean_r hlt
        rw [← hmean_r, pos_iff_ne_zero]; intro hq0
        rw [hq0, ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr (one_div_pos.mpr hp1_pos)),
          ENNReal.mul_top (ENNReal.ofReal_pos.mpr
            (Real.rpow_pos_of_pos (hr₁.trans hr_mem.1) _)).ne'] at hlt
        exact lt_irrefl ⊤ hlt
      let q' := p / (p - 1)
      have hpq : p.HolderConjugate q' := Real.HolderConjugate.conjExponent hp
      let F : ℝ → ℝ≥0∞ := fun r ↦
        (ENNReal.ofReal (r ^ (n - 1)) * sphericalMean Q' x₀ r) ^ (1 / p) * η r
      let G : ℝ → ℝ≥0∞ := fun r ↦
        (ENNReal.ofReal (r ^ (n - 1)) * sphericalMean Q' x₀ r) ^ (-(1 / p))
      have hmeas_base : Measurable (fun r : ℝ ↦
          ENNReal.ofReal (r ^ (n - 1)) * sphericalMean Q' x₀ r) :=
        (ENNReal.measurable_ofReal.comp (measurable_id.pow_const (n - 1))).mul hmeanQ'_meas
      have hFG : F * G =ᵐ[volume.restrict (Ioo r₁ r₂)] η := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hmean_ae, hq_pos_ae, hq_fin_Ioo] with
          r hr_mem hmean_r hq_pos hq_ne
        set B := ENNReal.ofReal (r ^ (n - 1)) * sphericalMean Q' x₀ r
        have hB_pos : 0 < B := ENNReal.mul_pos
          (ENNReal.ofReal_pos.mpr (pow_pos (hr₁.trans hr_mem.1) _)).ne' (hmean_r ▸ hq_pos).ne'
        have hB_ne_top : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hmean_r ▸ hq_ne)
        dsimp [F, G, B]
        rw [mul_comm (B ^ (1 / p)) (η r), mul_assoc,
          ← ENNReal.rpow_add _ _ hB_pos.ne' hB_ne_top, add_neg_cancel, ENNReal.rpow_zero, mul_one]
      have hFp_int : (∫⁻ r in Ioo r₁ r₂, F r ^ p) = J := lintegral_congr_ae (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hmean_ae] with r _ hmean_r
        dsimp [F]; rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp0.ne', ENNReal.rpow_one, hmean_r])
      have hGq'_int : (∫⁻ r in Ioo r₁ r₂, G r ^ q') = I := lintegral_congr_ae (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hmean_ae, hq_pos_ae, hq_fin_Ioo] with
          r hr_mem hmean_r hq_pos hq_ne
        have hr_pos : 0 < r := hr₁.trans hr_mem.1
        dsimp [G]
        rw [← ENNReal.rpow_mul, show -(1 / p) * q' = -(1 / (p - 1)) by
              dsimp [q']; field_simp [hp0.ne', hp1_pos.ne'],
          ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top (hmean_r ▸ hq_ne), hmean_r]
        congr 1
        rw [ENNReal.ofReal_rpow_of_pos (pow_pos hr_pos _), ← Real.rpow_natCast r (n - 1),
          ← Real.rpow_mul hr_pos.le]
        congr 2; rw [Nat.cast_sub hn1, Nat.cast_one]; ring)
      have hholder : (1 : ℝ≥0∞) ≤ J ^ (1 / p) * I ^ (1 / q') :=
        calc (1 : ℝ≥0∞) = ∫⁻ r in Ioo r₁ r₂, η r := hη1.symm
          _ = ∫⁻ r in Ioo r₁ r₂, (F * G) r := lintegral_congr_ae hFG.symm
          _ ≤ (∫⁻ r in Ioo r₁ r₂, F r ^ p) ^ (1 / p) * (∫⁻ r in Ioo r₁ r₂, G r ^ q') ^ (1 / q') :=
              ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioo r₁ r₂)) hpq
                ((hmeas_base.pow_const (1 / p)).aemeasurable.mul hη)
                (hmeas_base.pow_const (-(1 / p))).aemeasurable
          _ = J ^ (1 / p) * I ^ (1 / q') := by rw [hFp_int, hGq'_int]
      have hholder_p : (1 : ℝ≥0∞) ≤ I ^ (p - 1) * J := by
        have hpow := ENNReal.rpow_le_rpow hholder hp0.le
        rw [ENNReal.one_rpow, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp0.ne', ENNReal.rpow_one, ← ENNReal.rpow_mul,
          show 1 / q' * p = p - 1 by dsimp [q']; field_simp [hp0.ne', hp1_pos.ne'],
          mul_comm] at hpow
        exact hpow
      have hI_pos : 0 < I := by
        by_contra hI0; rw [not_lt, nonpos_iff_eq_zero] at hI0
        rw [hI0, ENNReal.zero_rpow_of_pos hp1_pos, zero_mul] at hholder_p
        exact not_lt_of_ge hholder_p zero_lt_one
      have hinv_le : (1 : ℝ≥0∞) / I ^ (p - 1) ≤ J := by
        rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.rpow_pos hI_pos hI_top).ne')
          (Or.inl (ENNReal.rpow_ne_top_of_nonneg hp1_pos.le hI_top))]
        exact mul_comm (I ^ (p - 1)) J ▸ hholder_p
      calc ENNReal.ofReal (unitSphereArea n) / I ^ (p - 1)
          = ENNReal.ofReal (unitSphereArea n) * ((1 : ℝ≥0∞) / I ^ (p - 1)) := by
            rw [div_eq_mul_inv, one_div]
        _ ≤ ENNReal.ofReal (unitSphereArea n) * J := mul_le_mul_right hinv_le _

/-- Salimov's integral criterion for ring $Q$-homeomorphisms when $\partial D \neq \emptyset$,
stated directly in terms of $d_0 = \mathrm{dist}(x_0, \partial D) > 0$. -/
theorem isRingQHomeomorphismAt_iff_modulus_le_of_frontier_nonempty {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ} (hp : 1 < p) {Q : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hD_open : IsOpen D) (hD_conn : IsConnected D) (hx₀ : x₀ ∈ D)
    (hfr : (frontier D).Nonempty) (hQ : AEMeasurable Q (volume.restrict D))
    (hf : ContinuousOn f D) (hinj : Set.InjOn f D)
    (hq_fin : ∀ᵐ r ∂volume.restrict (Ioo 0 (Metric.infDist x₀ (frontier D))),
      sphericalMean Q x₀ r ≠ ⊤) :
    IsRingQHomeomorphismAt p Q f D x₀ ↔
      ∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ < r₂ → r₂ < Metric.infDist x₀ (frontier D) →
        conformalPModulusExt n p (Metric.connectingCurves (f '' Metric.sphere x₀ r₁)
            (f '' Metric.sphere x₀ r₂) (f '' Metric.sphericalRing r₁ r₂ x₀)) ≤
          ENNReal.ofReal (unitSphereArea n) / (∫⁻ r in Ioo r₁ r₂,
            ENNReal.ofReal (r ^ (-((n - 1 : ℝ) / (p - 1)))) *
              sphericalMean Q x₀ r ^ (-(1 / (p - 1)))) ^ (p - 1) := by
  have hset_eq : {r : ℝ | 0 < r ∧ ENNReal.ofReal r < Metric.infEDist x₀ (frontier D)} =
      Ioo 0 (Metric.infDist x₀ (frontier D)) := by
    ext r; simp only [mem_ofPred_eq, mem_Ioo]
    exact ⟨fun ⟨hr0, hlt⟩ ↦ ⟨hr0, (ofReal_lt_infEDist_iff_lt_infDist hfr x₀ hr0.le).mp hlt⟩,
      fun ⟨hr0, hlt⟩ ↦ ⟨hr0, (ofReal_lt_infEDist_iff_lt_infDist hfr x₀ hr0.le).mpr hlt⟩⟩
  rw [isRingQHomeomorphismAt_iff_modulus_le hn hp hD_open hD_conn hx₀ hQ hf hinj (by rwa [hset_eq])]
  exact ⟨fun h _ _ hr₁ hr hr₂ ↦
      h hr₁ hr ((ofReal_lt_infEDist_iff_lt_infDist hfr x₀ (hr₁.trans hr).le).mpr hr₂),
    fun h _ _ hr₁ hr hr₂ ↦
      h hr₁ hr ((ofReal_lt_infEDist_iff_lt_infDist hfr x₀ (hr₁.trans hr).le).mp hr₂)⟩

/-- Salimov's integral criterion for ring $Q$-homeomorphisms on any proper domain
$D \subsetneq \mathbb{R}^n$ ($n \ge 2$), where $\partial D \neq \emptyset$ and
$0 < \mathrm{dist}(x_0, \partial D)$ hold automatically. -/
theorem isRingQHomeomorphismAt_iff_modulus_le_of_ne_univ {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ} (hp : 1 < p) {Q : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hD_open : IsOpen D) (hD_conn : IsConnected D) (hx₀ : x₀ ∈ D) (hD_ne : D ≠ univ)
    (hQ : AEMeasurable Q (volume.restrict D)) (hf : ContinuousOn f D) (hinj : Set.InjOn f D)
    (hq_fin : ∀ᵐ r ∂volume.restrict (Ioo 0 (Metric.infDist x₀ (frontier D))),
      sphericalMean Q x₀ r ≠ ⊤) :
    IsRingQHomeomorphismAt p Q f D x₀ ↔
      ∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ < r₂ → r₂ < Metric.infDist x₀ (frontier D) →
        conformalPModulusExt n p (Metric.connectingCurves (f '' Metric.sphere x₀ r₁)
            (f '' Metric.sphere x₀ r₂) (f '' Metric.sphericalRing r₁ r₂ x₀)) ≤
          ENNReal.ofReal (unitSphereArea n) / (∫⁻ r in Ioo r₁ r₂,
            ENNReal.ofReal (r ^ (-((n - 1 : ℝ) / (p - 1)))) *
              sphericalMean Q x₀ r ^ (-(1 / (p - 1)))) ^ (p - 1) :=
  isRingQHomeomorphismAt_iff_modulus_le_of_frontier_nonempty hn hp hD_open hD_conn hx₀
    (infDist_frontier_pos_of_ne_univ hD_open hx₀ hD_ne).1 hQ hf hinj hq_fin

/-- The identity map on any domain $D \subseteq \mathbb{R}^n$ ($n \ge 2$) is a ring
$1$-homeomorphism at every $x_0 \in D$ with respect to the $p$-modulus ($p > 1$). -/
theorem isRingQHomeomorphismAt_id_one {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD_open : IsOpen D) (hD_conn : IsConnected D)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ D) :
    IsRingQHomeomorphismAt p (fun _ ↦ 1) id D x₀ := by
  have hn0 : 0 < n := by omega
  have hn1 : 1 ≤ n := by omega
  have hmeas_set : MeasurableSet
      {r : ℝ | 0 < r ∧ ENNReal.ofReal r < Metric.infEDist x₀ (frontier D)} :=
    measurableSet_Ioi.inter
      (ENNReal.continuous_ofReal.isOpen_preimage _ isOpen_Iio).measurableSet
  have hq_fin : ∀ᵐ r ∂volume.restrict
      {r : ℝ | 0 < r ∧ ENNReal.ofReal r < Metric.infEDist x₀ (frontier D)},
      sphericalMean (fun _ ↦ (1 : ℝ≥0∞)) x₀ r ≠ ⊤ := by
    filter_upwards [ae_restrict_mem hmeas_set] with r hr
    rw [sphericalMean_const hn0 1 x₀ hr.1]; exact ENNReal.one_ne_top
  rw [isRingQHomeomorphismAt_iff_modulus_le hn hp hD_open hD_conn hx₀
    measurable_const.aemeasurable continuous_id.continuousOn (injOn_id (s := D)) hq_fin]
  intro r₁ r₂ hr₁ hr _
  simp only [image_id]
  rw [conformalPModulusExt_sphericalRing hn1 hp x₀ hr₁ hr]
  have hlint_eq : (∫⁻ r in Ioo r₁ r₂, ENNReal.ofReal (r ^ (-((n - 1 : ℝ) / (p - 1)))) *
        sphericalMean (fun _ ↦ (1 : ℝ≥0∞)) x₀ r ^ (-(1 / (p - 1)))) =
      ENNReal.ofReal (∫ r in r₁..r₂, r ^ (-((n - 1 : ℝ) / (p - 1)))) := by
    have hpt : (fun r ↦ ENNReal.ofReal (r ^ (-((n - 1 : ℝ) / (p - 1)))) *
        sphericalMean (fun _ ↦ (1 : ℝ≥0∞)) x₀ r ^ (-(1 / (p - 1)))) =ᵐ[
          volume.restrict (Ioo r₁ r₂)] fun r ↦ ENNReal.ofReal (r ^ (-((n - 1 : ℝ) / (p - 1)))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr_mem
      rw [sphericalMean_const hn0 1 x₀ (hr₁.trans hr_mem.1), ENNReal.one_rpow, mul_one]
    have hint : IntegrableOn (fun r : ℝ ↦ r ^ (-((n - 1 : ℝ) / (p - 1)))) (Ioo r₁ r₂) :=
      (continuousOn_id.rpow_const fun r (hr' : r ∈ Icc r₁ r₂) ↦
        Or.inl (hr₁.trans_le hr'.1).ne').integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hnn : 0 ≤ᵐ[volume.restrict (Ioo r₁ r₂)] fun r : ℝ ↦ r ^ (-((n - 1 : ℝ) / (p - 1))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr' using
        Real.rpow_nonneg (hr₁.trans hr'.1).le _
    rw [lintegral_congr_ae hpt, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
      intervalIntegral.integral_of_le hr.le, integral_Ioc_eq_integral_Ioo]
  have hint_pos : 0 < ∫ r in r₁..r₂, r ^ (-((n - 1 : ℝ) / (p - 1))) :=
    intervalIntegral.integral_pos hr
      (continuousOn_id.rpow_const fun r hr' ↦ Or.inl (hr₁.trans_le hr'.1).ne')
      (fun r hr' ↦ Real.rpow_nonneg (hr₁.trans hr'.1).le _)
      ⟨(r₁ + r₂) / 2, ⟨by linarith, by linarith⟩, Real.rpow_pos_of_pos (by linarith) _⟩
  rw [hlint_eq, ENNReal.ofReal_rpow_of_pos hint_pos,
    ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hint_pos _)]

/-- Non-degenerate witness: the identity map on the planar unit disk $B^2(0, 1)$ is a ring
$1$-homeomorphism at $0$ for every $p > 1$. -/
theorem isRingQHomeomorphismAt_id_unitBall_plane {p : ℝ} (hp : 1 < p) :
    IsRingQHomeomorphismAt p (fun _ ↦ 1) id (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) 0 :=
  isRingQHomeomorphismAt_id_one le_rfl hp Metric.isOpen_ball
    ((convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isConnected
      ⟨0, Metric.mem_ball_self zero_lt_one⟩) (Metric.mem_ball_self zero_lt_one)

/-- Non-degenerate negative witness: the identity map on the planar unit disk $B^2(0, 1)$ is
not a ring $0$-homeomorphism at $0$ for any $p > 1$. -/
theorem not_isRingQHomeomorphismAt_id_zero_unitBall_plane {p : ℝ} (hp : 1 < p) :
    ¬ IsRingQHomeomorphismAt p 0 id (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) 0 := by
  rintro ⟨_, _, _, _, _, _, _, hmod⟩
  have hr₂ : ENNReal.ofReal (1 / 2) < Metric.infEDist (0 : EuclideanSpace ℝ (Fin 2))
      (frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
    rw [infEDist_frontier_ball (by omega) 0 zero_lt_one, ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_one.mpr (by norm_num)
  have hη1 : ∫⁻ _ in Ioo (1 / 4 : ℝ) (1 / 2), ENNReal.ofReal 4 = 1 := by
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
      ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  have hineq := hmod (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2)
    hr₂ (fun _ ↦ ENNReal.ofReal 4) measurable_const.aemeasurable hη1
  have hsub : Metric.sphericalRing (1 / 4) (1 / 2) (0 : EuclideanSpace ℝ (Fin 2)) ⊆
      Metric.ball 0 1 := fun x hx ↦ by
    rw [Metric.sphericalRing_eq_ball_diff_closedBall] at hx
    exact Metric.ball_subset_ball (by norm_num) hx.1
  have hle0 : conformalPModulusExt 2 p
      (Metric.connectingCurves (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4))
        (Metric.sphere 0 (1 / 2)) (Metric.sphericalRing (1 / 4) (1 / 2) 0)) = 0 := by
    simp only [image_id, Pi.zero_apply, zero_mul, lintegral_zero] at hineq
    exact nonpos_iff_eq_zero.mp ((conformalPModulusExt_mono p
      (Metric.connectingCurves_mono Subset.rfl Subset.rfl hsub)).trans hineq)
  rw [conformalPModulusExt_sphericalRing (by omega : 1 ≤ 2) hp 0
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2)] at hle0
  have hint_pos : 0 < ∫ r in (1 / 4 : ℝ)..(1 / 2), r ^ (-((2 - 1 : ℝ) / (p - 1))) :=
    intervalIntegral.integral_pos (by norm_num)
      (continuousOn_id.rpow_const fun r hr' ↦ Or.inl (by linarith [hr'.1] : r ≠ 0))
      (fun r hr' ↦ Real.rpow_nonneg (by linarith [hr'.1]) _)
      ⟨3 / 8, by norm_num, Real.rpow_pos_of_pos (by norm_num) _⟩
  exact (ENNReal.ofReal_pos.mpr
    (div_pos (unitSphereArea_pos (by omega)) (Real.rpow_pos_of_pos hint_pos _))).ne' hle0

end SalimovCriterion

section SalimovKlishchukBallVolume

/-- **Salimov--Klishchuk ball-volume lower bound** (R. Salimov and B. Klishchuk, *An extremal
problem for the volume functional*, Matematychni Studii 50(1), 2018): let $n \ge 2$, $p > n$,
and let $f : D \to f(D) \subseteq \mathbb{R}^n$ be a ring $Q$-homeomorphism at $x_0 \in D$ with
respect to the $p$-modulus. If $q_{x_0}(t) \le q_0 t^{-\alpha}$ for Lebesgue-almost every
$t \in (0, r)$ ($q_0 > 0$, $\alpha \ge 0$, $0 < r < \mathrm{edist}(x_0, \partial D)$), then
$\mathrm{vol}(f(B(x_0, r))) \ge \Omega_n ((p - n)/(\alpha + p - n))^{n(p - 1)/(p - n)}
q_0^{n/(n - p)} r^{n(\alpha + p - n)/(p - n)}$. -/
theorem measure_real_image_ball_ge_of_isRingQHomeomorphismAt {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ} (hp : (n : ℝ) < p) {Q : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hf : IsRingQHomeomorphismAt p Q f D x₀) {r : ℝ} (hr0 : 0 < r)
    (hrD : ENNReal.ofReal r < Metric.infEDist x₀ (frontier D))
    {q₀ α : ℝ} (hq₀ : 0 < q₀) (hα : 0 ≤ α)
    (hq : ∀ᵐ t ∂volume.restrict (Ioo 0 r), sphericalMean Q x₀ t ≤ ENNReal.ofReal (q₀ * t ^ (-α))) :
    Metric.unitBallVolume n * ((p - n) / (α + p - n)) ^ ((n : ℝ) * (p - 1) / (p - n)) *
        q₀ ^ ((n : ℝ) / ((n : ℝ) - p)) * r ^ ((n : ℝ) * (α + p - n) / (p - n)) ≤
      volume.real (f '' Metric.ball x₀ r) := by
  have hn0 : 0 < n := by omega
  have hn1 : 1 ≤ n := by omega
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa [finrank_euclideanSpace_fin] using hn0)
  have hp1 : 1 < p := lt_trans (by exact_mod_cast (by omega : 1 < n)) hp
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  have hpn_pos : 0 < p - n := sub_pos.mpr hp
  have hαpn_pos : 0 < α + p - n := by linarith
  have hD_open : IsOpen D := hf.1
  have hx₀ : x₀ ∈ D := hf.2.2.1
  have hQ : AEMeasurable Q (volume.restrict D) := hf.2.2.2.1
  have hcf : ContinuousOn f D := hf.2.2.2.2.1
  have hinjf : Set.InjOn f D := hf.2.2.2.2.2.1
  have hball_r : Metric.closedBall x₀ r ⊆ D := closedBall_subset_of_lt_infEdist hD_open hx₀ hrD
  have hball_sub : Metric.ball x₀ r ⊆ D := Metric.ball_subset_closedBall.trans hball_r
  have hf_ball : IsRingQHomeomorphismAt p Q f (Metric.ball x₀ r) x₀ :=
    hf.restrict_open hball_sub Metric.isOpen_ball
      ((convex_ball x₀ r).isConnected ⟨x₀, Metric.mem_ball_self hr0⟩) (Metric.mem_ball_self hr0)
  have hset_ball :
      {t : ℝ | 0 < t ∧ ENNReal.ofReal t < Metric.infEDist x₀ (frontier (Metric.ball x₀ r))} =
        Ioo 0 r := by
    ext t; simp only [mem_ofPred_eq, mem_Ioo, infEDist_frontier_ball hn1 x₀ hr0]
    exact ⟨fun ⟨ht0, hlt⟩ ↦ ⟨ht0, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0.le).mp hlt⟩,
      fun ⟨ht0, hlt⟩ ↦ ⟨ht0, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0.le).mpr hlt⟩⟩
  have hq_fin_ball : ∀ᵐ t ∂volume.restrict
      {t : ℝ | 0 < t ∧ ENNReal.ofReal t < Metric.infEDist x₀ (frontier (Metric.ball x₀ r))},
      sphericalMean Q x₀ t ≠ ⊤ := by
    rw [hset_ball]
    filter_upwards [hq] with t ht using ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht
  have hmod_le : ∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ < r₂ → r₂ < r →
      conformalPModulusExt n p (Metric.connectingCurves (f '' Metric.sphere x₀ r₁)
          (f '' Metric.sphere x₀ r₂) (f '' Metric.sphericalRing r₁ r₂ x₀)) ≤
        ENNReal.ofReal (unitSphereArea n) / (∫⁻ t in Ioo r₁ r₂,
          ENNReal.ofReal (t ^ (-((n - 1 : ℝ) / (p - 1)))) *
            sphericalMean Q x₀ t ^ (-(1 / (p - 1)))) ^ (p - 1) := fun hr₁ hr₁₂ hr₂r ↦
    (isRingQHomeomorphismAt_iff_modulus_le hn hp1 Metric.isOpen_ball
      ((convex_ball x₀ r).isConnected ⟨x₀, Metric.mem_ball_self hr0⟩) (Metric.mem_ball_self hr0)
      (hQ.mono_set hball_sub) (hcf.mono hball_sub) (hinjf.mono hball_sub)
      hq_fin_ball).mp hf_ball hr₁ hr₁₂ (by
        rw [infEDist_frontier_ball hn1 x₀ hr0]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (hr₁.trans hr₁₂).le).mpr hr₂r)
  set γ₁ : ℝ := (α + p - n) / (p - 1)
  have hγ₁_pos : 0 < γ₁ := div_pos hαpn_pos hp1_pos
  have hupper : ∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ < r₂ → r₂ < r →
      conformalPModulusExt n p (Metric.connectingCurves (f '' Metric.sphere x₀ r₁)
          (f '' Metric.sphere x₀ r₂) (f '' Metric.sphericalRing r₁ r₂ x₀)) ≤
        ENNReal.ofReal (unitSphereArea n * q₀ * γ₁ ^ (p - 1) *
          (r₂ ^ γ₁ - r₁ ^ γ₁) ^ (1 - p)) := fun {r₁ r₂} hr₁ hr₁₂ hr₂r ↦ by
    have hq_sub : ∀ᵐ t ∂volume.restrict (Ioo r₁ r₂),
        sphericalMean Q x₀ t ≤ ENNReal.ofReal (q₀ * t ^ (-α)) :=
      ae_mono (Measure.restrict_mono (Ioo_subset_Ioo hr₁.le hr₂r.le) le_rfl) hq
    set β : ℝ := (α + 1 - n) / (p - 1)
    have hβ_add : β + 1 = γ₁ := by dsimp [β, γ₁]; field_simp [hp1_pos.ne']; ring
    have hβ_ne : β ≠ -1 := fun h ↦ by linarith [show γ₁ = 0 by rw [← hβ_add, h]; ring]
    have hint_val : ∫ t in r₁..r₂, q₀ ^ (-(1 / (p - 1))) * t ^ β =
        q₀ ^ (-(1 / (p - 1))) * (r₂ ^ γ₁ - r₁ ^ γ₁) / γ₁ := by
      rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inr ⟨hβ_ne, notMem_uIcc_of_lt hr₁ (hr₁.trans hr₁₂)⟩), hβ_add]; ring
    have hdiff_pos : 0 < r₂ ^ γ₁ - r₁ ^ γ₁ := sub_pos.mpr (Real.rpow_lt_rpow hr₁.le hr₁₂ hγ₁_pos)
    have hint_pos : 0 < ∫ t in r₁..r₂, q₀ ^ (-(1 / (p - 1))) * t ^ β := by
      rw [hint_val]; exact div_pos (mul_pos (Real.rpow_pos_of_pos hq₀ _) hdiff_pos) hγ₁_pos
    have hdenom_ge : ENNReal.ofReal (∫ t in r₁..r₂, q₀ ^ (-(1 / (p - 1))) * t ^ β) ≤
        ∫⁻ t in Ioo r₁ r₂, ENNReal.ofReal (t ^ (-((n - 1 : ℝ) / (p - 1)))) *
          sphericalMean Q x₀ t ^ (-(1 / (p - 1))) := by
      have hint_meas : IntegrableOn (fun t : ℝ ↦ q₀ ^ (-(1 / (p - 1))) * t ^ β) (Ioo r₁ r₂) :=
        ((continuousOn_id.rpow_const fun t (ht : t ∈ Icc r₁ r₂) ↦
          Or.inl (hr₁.trans_le ht.1).ne').const_mul _).integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hnn : 0 ≤ᵐ[volume.restrict (Ioo r₁ r₂)] fun t : ℝ ↦ q₀ ^ (-(1 / (p - 1))) * t ^ β := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using
          mul_nonneg (Real.rpow_nonneg hq₀.le _) (Real.rpow_nonneg (hr₁.trans ht.1).le _)
      rw [intervalIntegral.integral_of_le hr₁₂.le, integral_Ioc_eq_integral_Ioo,
        ofReal_integral_eq_lintegral_ofReal hint_meas hnn]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hq_sub] with t ht hqt
      have ht_pos : 0 < t := hr₁.trans ht.1
      have hrpow_ge : ENNReal.ofReal (q₀ * t ^ (-α)) ^ (-(1 / (p - 1))) ≤
          sphericalMean Q x₀ t ^ (-(1 / (p - 1))) := by
        rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
        exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hqt (one_div_nonneg.mpr hp1_pos.le))
      have hrpow_eq : ENNReal.ofReal (q₀ * t ^ (-α)) ^ (-(1 / (p - 1))) =
          ENNReal.ofReal (q₀ ^ (-(1 / (p - 1))) * t ^ (α / (p - 1))) := by
        rw [ENNReal.ofReal_rpow_of_pos (mul_pos hq₀ (Real.rpow_pos_of_pos ht_pos _)),
          Real.mul_rpow hq₀.le (Real.rpow_nonneg ht_pos.le _), ← Real.rpow_mul ht_pos.le]
        congr 3; field_simp [hp1_pos.ne']
      calc ENNReal.ofReal (q₀ ^ (-(1 / (p - 1))) * t ^ β)
          = ENNReal.ofReal (t ^ (-((n - 1 : ℝ) / (p - 1)))) *
              ENNReal.ofReal (q₀ ^ (-(1 / (p - 1))) * t ^ (α / (p - 1))) := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht_pos.le _)]; congr 1
            rw [show t ^ (-((n - 1 : ℝ) / (p - 1))) * (q₀ ^ (-(1 / (p - 1))) * t ^ (α / (p - 1)))
              = q₀ ^ (-(1 / (p - 1))) * (t ^ (-((n - 1 : ℝ) / (p - 1))) * t ^ (α / (p - 1)))
              by ring, ← Real.rpow_add ht_pos]
            congr 2; dsimp [β]; field_simp [hp1_pos.ne']; ring
        _ = ENNReal.ofReal (t ^ (-((n - 1 : ℝ) / (p - 1)))) *
              ENNReal.ofReal (q₀ * t ^ (-α)) ^ (-(1 / (p - 1))) := by rw [hrpow_eq]
        _ ≤ ENNReal.ofReal (t ^ (-((n - 1 : ℝ) / (p - 1)))) *
              sphericalMean Q x₀ t ^ (-(1 / (p - 1))) := mul_le_mul_right hrpow_ge _
    have hpow_ge : ENNReal.ofReal ((∫ t in r₁..r₂, q₀ ^ (-(1 / (p - 1))) * t ^ β) ^ (p - 1)) ≤
        (∫⁻ t in Ioo r₁ r₂, ENNReal.ofReal (t ^ (-((n - 1 : ℝ) / (p - 1)))) *
          sphericalMean Q x₀ t ^ (-(1 / (p - 1)))) ^ (p - 1) := by
      rw [← ENNReal.ofReal_rpow_of_pos hint_pos]
      exact ENNReal.rpow_le_rpow hdenom_ge hp1_pos.le
    refine (hmod_le hr₁ hr₁₂ hr₂r).trans ((ENNReal.div_le_div_left hpow_ge _).trans_eq ?_)
    rw [← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hint_pos _)]; congr 1
    rw [hint_val, Real.div_rpow (mul_nonneg (Real.rpow_nonneg hq₀.le _) hdiff_pos.le) hγ₁_pos.le,
      Real.mul_rpow (Real.rpow_nonneg hq₀.le _) hdiff_pos.le, ← Real.rpow_mul hq₀.le,
      show -(1 / (p - 1)) * (p - 1) = (-1 : ℝ) by field_simp [hp1_pos.ne'],
      Real.rpow_neg_one, div_div_eq_mul_div, div_eq_mul_inv, mul_inv, inv_inv,
      ← Real.rpow_neg hdiff_pos.le, show -(p - 1) = 1 - p by ring]; ring
  set U₂ := f '' Metric.ball x₀ r
  have hU₂_open : IsOpen U₂ := isOpen_image_of_continuousOn_of_injOn Metric.isOpen_ball
    (hcf.mono hball_sub) (hinjf.mono hball_sub)
  have hU₂_conn : IsConnected U₂ :=
    ((convex_ball x₀ r).isConnected ⟨x₀, Metric.mem_ball_self hr0⟩).image f (hcf.mono hball_sub)
  have hU₂_bdd : Bornology.IsBounded U₂ :=
    ((isCompact_closedBall x₀ r).image_of_continuousOn (hcf.mono hball_r)).isBounded.subset
      (image_mono Metric.ball_subset_closedBall)
  have hU₂_pos : 0 < volume.real U₂ := by
    rw [measureReal_def, ENNReal.toReal_pos_iff]
    exact ⟨hU₂_open.measure_pos volume ⟨f x₀, ⟨x₀, Metric.mem_ball_self hr0, rfl⟩⟩,
      hU₂_bdd.measure_lt_top⟩
  set γ₀ : ℝ := (p - n) / ((n : ℝ) * (p - 1))
  have hstep_t : ∀ t ∈ Ioo (0 : ℝ) (r / 3),
      ((p - n) / (p - 1)) ^ (p - 1) *
          (volume.real U₂ / Metric.unitBallVolume n) ^ (-((p - n) / (n : ℝ))) ≤
        q₀ * γ₁ ^ (p - 1) * ((r - t) ^ γ₁ - (2 * t) ^ γ₁) ^ (1 - p) := fun t ht ↦ by
    have ht0 : 0 < t := ht.1
    have h2t : 2 * t < r - t := by linarith [ht.2]
    have hrt : r - t < r := by linarith
    have hball_t : Metric.closedBall x₀ t ⊆ D :=
      (Metric.closedBall_subset_closedBall (by linarith)).trans hball_r
    have hball_2t : Metric.closedBall x₀ (2 * t) ⊆ D :=
      (Metric.closedBall_subset_closedBall (by linarith)).trans hball_r
    have hball_rt : Metric.closedBall x₀ (r - t) ⊆ D :=
      (Metric.closedBall_subset_closedBall hrt.le).trans hball_r
    set K₁ := f '' Metric.closedBall x₀ t
    set U₁ := f '' Metric.ball x₀ (2 * t)
    set V₂ := f '' Metric.ball x₀ (r - t)
    have hK₁_cpt : IsCompact K₁ :=
      (isCompact_closedBall x₀ t).image_of_continuousOn (hcf.mono hball_t)
    have hK₁_pos : 0 < volume K₁ := lt_of_lt_of_le
      ((isOpen_image_of_continuousOn_of_injOn Metric.isOpen_ball
        (hcf.mono (Metric.ball_subset_closedBall.trans hball_t))
        (hinjf.mono (Metric.ball_subset_closedBall.trans hball_t))).measure_pos volume
        ⟨f x₀, ⟨x₀, Metric.mem_ball_self ht0, rfl⟩⟩)
      (measure_mono (image_mono Metric.ball_subset_closedBall))
    have hU₁_open : IsOpen U₁ := isOpen_image_of_continuousOn_of_injOn Metric.isOpen_ball
      (hcf.mono (Metric.ball_subset_closedBall.trans hball_2t))
      (hinjf.mono (Metric.ball_subset_closedBall.trans hball_2t))
    have hK₁U₁ : K₁ ⊆ U₁ := image_mono (Metric.closedBall_subset_ball (by linarith))
    have hV₂_open : IsOpen V₂ := isOpen_image_of_continuousOn_of_injOn Metric.isOpen_ball
      (hcf.mono (Metric.ball_subset_closedBall.trans hball_rt))
      (hinjf.mono (Metric.ball_subset_closedBall.trans hball_rt))
    have hcl_U₁ : closure U₁ = f '' Metric.closedBall x₀ (2 * t) :=
      closure_image_ball_eq hn1 x₀ (by positivity) (hcf.mono hball_2t)
    have hU₁V₂ : closure U₁ ⊆ V₂ := by
      rw [hcl_U₁]; exact image_mono (Metric.closedBall_subset_ball h2t)
    have hV₂U₂ : closure V₂ ⊆ U₂ := by
      rw [closure_image_ball_eq hn1 x₀ (by linarith) (hcf.mono hball_rt)]
      exact image_mono (Metric.closedBall_subset_ball hrt)
    have hdiff_ring : V₂ \ closure U₁ = f '' Metric.sphericalRing (2 * t) (r - t) x₀ := by
      rw [hcl_U₁, Metric.sphericalRing_eq_ball_diff_closedBall]
      ext y; refine ⟨?_, ?_⟩
      · rintro ⟨⟨x, hxB, rfl⟩, hyC⟩; exact ⟨x, ⟨hxB, fun hxC ↦ hyC ⟨x, hxC, rfl⟩⟩, rfl⟩
      · rintro ⟨x, ⟨hxB, hxC⟩, rfl⟩
        exact ⟨⟨x, hxB, rfl⟩, fun ⟨z, hzC, hzx⟩ ↦
          hxC ((hinjf (Metric.ball_subset_closedBall.trans hball_rt hxB)
            (hball_2t hzC) hzx.symm) ▸ hzC)⟩
    have hiso := conformalPModulusExt_condenser_isoperimetric hn hp hK₁_cpt hK₁_pos
      hU₁_open hK₁U₁ hV₂_open hU₁V₂ hU₂_open hU₂_conn hU₂_bdd hV₂U₂
    rw [frontier_image_ball_eq hn1 hcf hinjf x₀ (by positivity) hball_2t,
      frontier_image_ball_eq hn1 hcf hinjf x₀ (by linarith) hball_rt, hdiff_ring] at hiso
    have hcomb := hiso.trans (hupper (by positivity) h2t hrt)
    rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (mul_nonneg (unitSphereArea_nonneg n)
      hq₀.le) (Real.rpow_nonneg hγ₁_pos.le _))
      (Real.rpow_nonneg (sub_pos.mpr (Real.rpow_lt_rpow (by positivity) h2t hγ₁_pos)).le _))]
      at hcomb
    have hK₁_vol_pos : 0 < volume.real K₁ := by
      rw [measureReal_def, ENNReal.toReal_pos_iff]; exact ⟨hK₁_pos, hK₁_cpt.measure_lt_top⟩
    have hK₁_lt_U₂ : volume.real K₁ < volume.real U₂ := by
      have hdiff_ne : (U₂ \ K₁).Nonempty := by
        obtain ⟨ω, hω⟩ := (NormedSpace.sphere_nonempty (E := EuclideanSpace ℝ (Fin n))
          (x := 0) (r := 1)).mpr zero_le_one
        have hy_norm : ‖(x₀ + (2 * t) • (ω : EuclideanSpace ℝ (Fin n))) - x₀‖ = 2 * t := by
          rw [add_sub_cancel_left, norm_smul, mem_sphere_zero_iff_norm.mp hω, mul_one,
            Real.norm_of_nonneg (by positivity)]
        refine ⟨f (x₀ + (2 * t) • (ω : EuclideanSpace ℝ (Fin n))),
          ⟨x₀ + (2 * t) • (ω : EuclideanSpace ℝ (Fin n)),
            by rw [Metric.mem_ball, dist_eq_norm, hy_norm]; linarith, rfl⟩, ?_⟩
        rintro ⟨z, hzC, hzeq⟩
        have hz_eq := hinjf (hball_t hzC)
          (hball_sub (by rw [Metric.mem_ball, dist_eq_norm, hy_norm]; linarith)) hzeq
        have hz_le := Metric.mem_closedBall.mp hzC
        rw [hz_eq, dist_eq_norm, hy_norm] at hz_le; linarith
      have hK₁U₂ : K₁ ⊆ U₂ := hK₁U₁.trans
        (subset_closure.trans (hU₁V₂.trans (subset_closure.trans hV₂U₂)))
      have hdecomp : volume U₂ = volume K₁ + volume (U₂ \ K₁) := by
        rw [← Measure.restrict_apply_univ (μ := volume) (s := U₂),
          ← measure_add_measure_compl hK₁_cpt.measurableSet,
          Measure.restrict_apply hK₁_cpt.measurableSet, inter_eq_left.mpr hK₁U₂,
          Measure.restrict_apply hK₁_cpt.measurableSet.compl, inter_comm, Set.sdiff_eq]
      exact ENNReal.toReal_strict_mono hU₂_bdd.measure_lt_top.ne (hdecomp ▸
        ENNReal.lt_add_right hK₁_cpt.measure_lt_top.ne
          ((hU₂_open.sdiff hK₁_cpt.isClosed).measure_pos volume hdiff_ne).ne')
    have hbase_lt : (volume.real K₁ / Metric.unitBallVolume n) ^ γ₀ <
        (volume.real U₂ / Metric.unitBallVolume n) ^ γ₀ :=
      Real.rpow_lt_rpow (div_nonneg hK₁_vol_pos.le (Metric.unitBallVolume_pos n).le)
        (div_lt_div_of_pos_right hK₁_lt_U₂ (Metric.unitBallVolume_pos n))
        (div_pos hpn_pos (mul_pos (Nat.cast_pos.mpr hn0) hp1_pos))
    have hbase_ge : (volume.real U₂ / Metric.unitBallVolume n) ^ (-((p - n) / (n : ℝ))) ≤
        ((volume.real U₂ / Metric.unitBallVolume n) ^ γ₀ -
          (volume.real K₁ / Metric.unitBallVolume n) ^ γ₀) ^ (1 - p) := by
      have hpow_le := Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hbase_lt)
        (sub_le_self _ (Real.rpow_nonneg
          (div_nonneg hK₁_vol_pos.le (Metric.unitBallVolume_pos n).le) _))
        (by linarith : 1 - p ≤ 0)
      rw [← Real.rpow_mul (div_nonneg hU₂_pos.le (Metric.unitBallVolume_pos n).le),
        show γ₀ * (1 - p) = -((p - n) / (n : ℝ)) by
          dsimp [γ₀]; field_simp [hp1_pos.ne', (Nat.cast_ne_zero.mpr hn0.ne')]; ring] at hpow_le
      exact hpow_le
    have hcancel := (mul_le_mul_of_nonneg_left hbase_ge (mul_nonneg (unitSphereArea_nonneg n)
      (Real.rpow_nonneg (div_nonneg hpn_pos.le hp1_pos.le) _))).trans hcomb
    rw [mul_assoc (unitSphereArea n), mul_assoc (unitSphereArea n),
      mul_assoc (unitSphereArea n)] at hcancel
    exact le_of_mul_le_mul_left hcancel (unitSphereArea_pos hn0)
  have hlim : ((p - n) / (p - 1)) ^ (p - 1) *
      (volume.real U₂ / Metric.unitBallVolume n) ^ (-((p - n) / (n : ℝ))) ≤
      q₀ * γ₁ ^ (p - 1) * (r ^ γ₁) ^ (1 - p) := by
    have hcont_sub : ContinuousAt (fun t : ℝ ↦ (r - t) ^ γ₁ - (2 * t) ^ γ₁) 0 :=
      ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by dsimp; linarith [hr0]))).sub
        ((continuousAt_const.mul continuousAt_id).rpow_const (Or.inr hγ₁_pos.le))
    have hlim_val : Tendsto (fun t : ℝ ↦ (r - t) ^ γ₁ - (2 * t) ^ γ₁) (𝓝[>] 0) (𝓝 (r ^ γ₁)) := by
      have h0 : (r - (0 : ℝ)) ^ γ₁ - (2 * (0 : ℝ)) ^ γ₁ = r ^ γ₁ := by
        simp [Real.zero_rpow hγ₁_pos.ne']
      rw [← h0]; exact hcont_sub.tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto
      (Tendsto.const_mul _ (hlim_val.rpow_const (Or.inl (Real.rpow_pos_of_pos hr0 _).ne'))) ?_
    filter_upwards [Ioo_mem_nhdsGT (div_pos hr0 (by norm_num : (0 : ℝ) < 3))] with t ht using
      hstep_t t ht
  set V := volume.real U₂
  have hV_div_pos : 0 < V / Metric.unitBallVolume n := div_pos hU₂_pos (Metric.unitBallVolume_pos n)
  rw [Real.rpow_neg hV_div_pos.le] at hlim
  have hbase_r_pos : 0 < (V / Metric.unitBallVolume n) ^ ((p - n) / (n : ℝ)) :=
    Real.rpow_pos_of_pos hV_div_pos _
  have hmul1 : ((p - n) / (p - 1)) ^ (p - 1) ≤ q₀ * γ₁ ^ (p - 1) * (r ^ γ₁) ^ (1 - p) *
      (V / Metric.unitBallVolume n) ^ ((p - n) / (n : ℝ)) := by
    have := mul_le_mul_of_nonneg_right hlim hbase_r_pos.le
    rwa [mul_assoc, inv_mul_cancel₀ hbase_r_pos.ne', mul_one] at this
  have hγ₁_pow_pos : 0 < γ₁ ^ (p - 1) := Real.rpow_pos_of_pos hγ₁_pos _
  have hr_pow_pos : 0 < (r ^ γ₁) ^ (1 - p) :=
    Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hr0 _) _
  have hmul2 : ((p - n) / (α + p - n)) ^ (p - 1) * q₀⁻¹ * r ^ (α + p - n) ≤
      (V / Metric.unitBallVolume n) ^ ((p - n) / (n : ℝ)) := by
    have hdiv := div_le_div_of_nonneg_right hmul1
      (mul_nonneg (mul_nonneg hq₀.le hγ₁_pow_pos.le) hr_pow_pos.le)
    rw [mul_div_cancel_left₀ _
      (mul_ne_zero (mul_ne_zero hq₀.ne' hγ₁_pow_pos.ne') hr_pow_pos.ne')] at hdiv
    refine le_of_eq_of_le ?_ hdiv
    have hquot : ((p - n) / (p - 1)) ^ (p - 1) / γ₁ ^ (p - 1) =
        ((p - n) / (α + p - n)) ^ (p - 1) := by
      rw [← Real.div_rpow (div_nonneg hpn_pos.le hp1_pos.le) hγ₁_pos.le]
      congr 1; dsimp [γ₁]; field_simp [hp1_pos.ne', hαpn_pos.ne']
    have hr_inv : ((r ^ γ₁) ^ (1 - p))⁻¹ = r ^ (α + p - n) := by
      rw [← Real.rpow_mul hr0.le, ← Real.rpow_neg hr0.le]
      congr 1; dsimp [γ₁]; field_simp [hp1_pos.ne']; ring
    rw [← hquot, ← hr_inv]; field_simp [hq₀.ne', hγ₁_pow_pos.ne', hr_pow_pos.ne']
  have hfinal := Real.rpow_le_rpow
    (mul_nonneg (mul_nonneg (Real.rpow_nonneg (div_nonneg hpn_pos.le hαpn_pos.le) _)
      (inv_nonneg.mpr hq₀.le)) (Real.rpow_nonneg hr0.le _))
    hmul2 (div_pos (Nat.cast_pos.mpr hn0) hpn_pos).le
  rw [← Real.rpow_mul hV_div_pos.le,
    show (p - n) / (n : ℝ) * ((n : ℝ) / (p - n)) = 1 by
      field_simp [hpn_pos.ne', (Nat.cast_ne_zero.mpr hn0.ne')], Real.rpow_one] at hfinal
  have hfinal_mul : Metric.unitBallVolume n *
      (((p - n) / (α + p - n)) ^ (p - 1) * q₀⁻¹ * r ^ (α + p - n)) ^ ((n : ℝ) / (p - n)) ≤ V := by
    have h1 := (le_div_iff₀ (Metric.unitBallVolume_pos n)).mp hfinal; rwa [mul_comm] at h1
  refine le_trans ?_ hfinal_mul
  rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (div_nonneg hpn_pos.le hαpn_pos.le) _)
      (inv_nonneg.mpr hq₀.le)) (Real.rpow_nonneg hr0.le _),
    Real.mul_rpow (Real.rpow_nonneg (div_nonneg hpn_pos.le hαpn_pos.le) _) (inv_nonneg.mpr hq₀.le),
    ← Real.rpow_mul (div_nonneg hpn_pos.le hαpn_pos.le), ← Real.rpow_neg_one q₀,
    ← Real.rpow_mul hq₀.le, ← Real.rpow_mul hr0.le,
    show (p - 1) * ((n : ℝ) / (p - n)) = (n : ℝ) * (p - 1) / (p - n) by ring,
    show (-1 : ℝ) * ((n : ℝ) / (p - n)) = (n : ℝ) / ((n : ℝ) - p) by
      field_simp [hpn_pos.ne', (sub_ne_zero.mpr hp.ne)]; ring,
    show (α + p - n) * ((n : ℝ) / (p - n)) = (n : ℝ) * (α + p - n) / (p - n) by ring,
    ← mul_assoc, ← mul_assoc]

/-- Extended-real (`ℝ≥0∞`) version of
`MeasureTheory.measure_real_image_ball_ge_of_isRingQHomeomorphismAt`. -/
theorem measure_image_ball_ge_of_isRingQHomeomorphismAt {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ} (hp : (n : ℝ) < p) {Q : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hf : IsRingQHomeomorphismAt p Q f D x₀) {r : ℝ} (hr0 : 0 < r)
    (hrD : ENNReal.ofReal r < Metric.infEDist x₀ (frontier D))
    {q₀ α : ℝ} (hq₀ : 0 < q₀) (hα : 0 ≤ α)
    (hq : ∀ᵐ t ∂volume.restrict (Ioo 0 r), sphericalMean Q x₀ t ≤ ENNReal.ofReal (q₀ * t ^ (-α))) :
    ENNReal.ofReal (Metric.unitBallVolume n *
        ((p - n) / (α + p - n)) ^ ((n : ℝ) * (p - 1) / (p - n)) *
        q₀ ^ ((n : ℝ) / ((n : ℝ) - p)) * r ^ ((n : ℝ) * (α + p - n) / (p - n))) ≤
      volume (f '' Metric.ball x₀ r) := by
  have hreal := measure_real_image_ball_ge_of_isRingQHomeomorphismAt hn hp hf hr0 hrD hq₀ hα hq
  have hfin : volume (f '' Metric.ball x₀ r) ≠ ⊤ :=
    (((isCompact_closedBall x₀ r).image_of_continuousOn
      (hf.2.2.2.2.1.mono (closedBall_subset_of_lt_infEdist hf.1 hf.2.2.1 hrD))).isBounded.subset
        (image_mono Metric.ball_subset_closedBall)).measure_lt_top.ne
  rw [← ENNReal.ofReal_toReal hfin]; exact ENNReal.ofReal_le_ofReal hreal

/-- **Salimov--Klishchuk ball-volume lower bound on a bounded domain** (R. Salimov and
B. Klishchuk, *An extremal problem for the volume functional*, Matematychni Studii 50(1), 2018):
for a ring $Q$-homeomorphism $f : D \to f(D) \subseteq \mathbb{R}^n$ ($n \ge 2$, $p > n$) on a
bounded domain $D \ni x_0$ with $q_{x_0}(t) \le q_0 t^{-\alpha}$ for a.e.
$t \in (0, \mathrm{dist}(x_0, \partial D))$,
$\mathrm{vol}(f(B(x_0, r))) \ge \Omega_n ((p - n)/(\alpha + p - n))^{n(p - 1)/(p - n)}
q_0^{n/(n - p)} r^{n(\alpha + p - n)/(p - n)}$ for all $r \in (0, \mathrm{dist}(x_0, \partial D))$.
-/
theorem measure_real_image_ball_ge_of_isRingQHomeomorphismAt_of_isBounded {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ} (hp : (n : ℝ) < p) {Q : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hf : IsRingQHomeomorphismAt p Q f D x₀) (hD_bdd : Bornology.IsBounded D)
    {q₀ α : ℝ} (hq₀ : 0 < q₀) (hα : 0 ≤ α)
    (hq : ∀ᵐ t ∂volume.restrict (Ioo 0 (Metric.infDist x₀ (frontier D))),
      sphericalMean Q x₀ t ≤ ENNReal.ofReal (q₀ * t ^ (-α)))
    {r : ℝ} (hr : r ∈ Ioo 0 (Metric.infDist x₀ (frontier D))) :
    Metric.unitBallVolume n * ((p - n) / (α + p - n)) ^ ((n : ℝ) * (p - 1) / (p - n)) *
        q₀ ^ ((n : ℝ) / ((n : ℝ) - p)) * r ^ ((n : ℝ) * (α + p - n) / (p - n)) ≤
      volume.real (f '' Metric.ball x₀ r) :=
  measure_real_image_ball_ge_of_isRingQHomeomorphismAt hn hp hf hr.1
    ((ofReal_lt_infEDist_iff_lt_infDist
      (infDist_frontier_pos_of_ne_univ hf.1 hf.2.2.1 (ne_univ_of_isBounded (by omega) hD_bdd)).1
      x₀ hr.1.le).mpr hr.2) hq₀ hα
    (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hr.2.le) le_rfl) hq)

/-- Extended-real (`ℝ≥0∞`) version of
`MeasureTheory.measure_real_image_ball_ge_of_isRingQHomeomorphismAt_of_isBounded`. -/
theorem measure_image_ball_ge_of_isRingQHomeomorphismAt_of_isBounded {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ} (hp : (n : ℝ) < p) {Q : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hf : IsRingQHomeomorphismAt p Q f D x₀) (hD_bdd : Bornology.IsBounded D)
    {q₀ α : ℝ} (hq₀ : 0 < q₀) (hα : 0 ≤ α)
    (hq : ∀ᵐ t ∂volume.restrict (Ioo 0 (Metric.infDist x₀ (frontier D))),
      sphericalMean Q x₀ t ≤ ENNReal.ofReal (q₀ * t ^ (-α)))
    {r : ℝ} (hr : r ∈ Ioo 0 (Metric.infDist x₀ (frontier D))) :
    ENNReal.ofReal (Metric.unitBallVolume n *
        ((p - n) / (α + p - n)) ^ ((n : ℝ) * (p - 1) / (p - n)) *
        q₀ ^ ((n : ℝ) / ((n : ℝ) - p)) * r ^ ((n : ℝ) * (α + p - n) / (p - n))) ≤
      volume (f '' Metric.ball x₀ r) :=
  measure_image_ball_ge_of_isRingQHomeomorphismAt hn hp hf hr.1
    ((ofReal_lt_infEDist_iff_lt_infDist
      (infDist_frontier_pos_of_ne_univ hf.1 hf.2.2.1 (ne_univ_of_isBounded (by omega) hD_bdd)).1
      x₀ hr.1.le).mpr hr.2) hq₀ hα
    (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hr.2.le) le_rfl) hq)

end SalimovKlishchukBallVolume

end MeasureTheory
