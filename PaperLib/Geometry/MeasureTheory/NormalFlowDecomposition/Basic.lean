module

public import PaperLib.Geometry.MeasureTheory.DivergenceMeasureField
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Basic

import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Covering.HausdorffDensity

/-!
# Upper $1$-Density and $\mathcal{H}^1$-Diffuseness for Normal Flows

This module develops under standard Lean axioms the upper $1$-density and
$\mathcal{H}^1$-diffuseness foundations underlying Šilhavý's structure theorem for
divergence-measure vector fields $\mathcal{DM}^n(\mathbb{R}^n)$ and normal $1$-current
decompositions:

1. **Upper $1$-dimensional density (`MeasureTheory.upperDensity1`,
   `MeasureTheory.densitySupport1`)**:
   proves lower semicontinuity of $x \mapsto \mu(B(x, r))$, establishes a countable rational
   $\inf$-$\sup$ formula for the upper $1$-density $\Theta^{*1}(\mu, x) = \limsup_{r \to 0^+}
   \mu(B(x, r)) / (2r)$, and deduces Borel measurability of $\Theta^{*1}(\mu, \cdot)$ and of the
   positive-density support $S_\mu = \{x \mid \Theta^{*1}(\mu, x) > 0\}$.
2. **$\mathcal{H}^1$-diffuseness and countably $1$-rectifiable nullity**:
   using the upper Hausdorff density comparison (`Measure.measure_le_mul_hausdorffMeasure`), proves
   that $F \llcorner S_{|F|}^c$ is $\mathcal{H}^1$-diffuse for every bounded-variation vector
   measure $F$, that every $\mathcal{H}^1$-diffuse field vanishes on every Borel countably
   $1$-rectifiable set, and that any Borel set on which an $\mathcal{H}^1$-diffuse field has
   strictly positive upper $1$-density is both $\mathcal{H}^1$-null and $|F|$-null.

## Main declarations

- `MeasureTheory.upperDensity1`, `MeasureTheory.densitySupport1`,
  `MeasureTheory.measurable_upperDensity1`, `MeasureTheory.measurableSet_densitySupport1`
- `MeasureTheory.isH1Diffuse_restrict_compl_densitySupport1`,
  `MeasureTheory.IsH1Diffuse.variation_eq_zero_of_countablyRectifiable`,
  `MeasureTheory.hausdorffMeasure_eq_zero_of_isH1Diffuse_and_density_pos`,
  `MeasureTheory.variation_eq_zero_of_isH1Diffuse_and_density_pos`
-/

public section

open Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace MeasureTheory

/-! ### Section 1: Upper $1$-Dimensional Density and Borel Measurability -/

section UpperDensity

variable {n : ℕ}

/-- The upper $1$-dimensional density of a Borel measure $\mu$ on $\mathbb{R}^n$ at $x$,
defined as $\Theta^{*1}(\mu, x) = \limsup_{r \to 0^+} \mu(B(x, r)) / (2r)$. -/
noncomputable def upperDensity1 (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  limsup (fun r : ℝ ↦ μ (Metric.ball x r) / ENNReal.ofReal (2 * r)) (𝓝[>] 0)

/-- Definitional expansion of `upperDensity1`. -/
theorem upperDensity1_def (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    upperDensity1 μ x =
      limsup (fun r : ℝ ↦ μ (Metric.ball x r) / ENNReal.ofReal (2 * r)) (𝓝[>] 0) := by
  rfl

/-- The positive upper $1$-density support $S_\mu = \{x \in \mathbb{R}^n \mid
\Theta^{*1}(\mu, x) > 0\}$. -/
def densitySupport1 (μ : Measure (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | 0 < upperDensity1 μ x}

/-- Definitional expansion of `densitySupport1`. -/
theorem mem_densitySupport1_iff (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ densitySupport1 μ ↔ 0 < upperDensity1 μ x :=
  Iff.rfl

/-- For every Borel measure $\mu$ on $\mathbb{R}^n$ and every radius $r \in \mathbb{R}$, the
open-ball measure function $x \mapsto \mu(B(x, r))$ is lower semicontinuous. -/
private lemma lowerSemicontinuous_measure_ball (μ : Measure (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    LowerSemicontinuous (fun x : EuclideanSpace ℝ (Fin n) ↦ μ (Metric.ball x r)) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro c
  rw [isOpen_iff_mem_nhds]
  intro x hx
  simp only [mem_preimage, mem_Ioi] at hx ⊢
  by_cases hr : r ≤ 0
  · simp [Metric.ball_eq_empty.mpr hr] at hx
  have hr_pos : 0 < r := lt_of_not_ge hr
  have hUnion : Metric.ball x r = ⋃ k : ℕ, Metric.ball x (r - r / (k + 2 : ℝ)) := by
    ext y; simp only [Metric.mem_ball, mem_iUnion]
    refine ⟨fun hy ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr hy) hr_pos)
      refine ⟨k, ?_⟩
      have h1 : r / ((k : ℝ) + 2) < r / ((k : ℝ) + 1) :=
        div_lt_div_of_pos_left hr_pos (by positivity) (by linarith)
      have h2 : r / ((k : ℝ) + 1) < r - dist y x := by
        have := mul_lt_mul_of_pos_left hk hr_pos
        rwa [mul_one_div, mul_div_cancel₀ _ hr_pos.ne'] at this
      linarith
    · linarith [div_pos hr_pos (by positivity : (0 : ℝ) < k + 2)]
  have hmono : Monotone (fun k : ℕ ↦ Metric.ball x (r - r / (k + 2 : ℝ))) :=
    fun _ _ hij ↦ Metric.ball_subset_ball (by gcongr)
  rw [hUnion, hmono.measure_iUnion] at hx
  obtain ⟨k, hk⟩ := lt_iSup_iff.mp hx
  have hδ : 0 < r / (k + 2 : ℝ) := div_pos hr_pos (by positivity)
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  refine hk.trans_le (measure_mono fun z hz ↦ ?_)
  simp only [Metric.mem_ball] at hy hz ⊢
  linarith [dist_triangle z x y, dist_comm x y]

/-- Countable rational $\inf$-$\sup$ representation of `upperDensity1`. -/
private lemma upperDensity1_eq_iInf_iSup_rat (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    upperDensity1 μ x =
      ⨅ (N : ℕ), ⨆ (q : {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) < 1 / (N + 1 : ℝ)}),
        μ (Metric.ball x q) / ENNReal.ofReal (2 * (q : ℝ)) := by
  have hbasis : (𝓝[>] (0 : ℝ)).HasBasis (fun _ : ℕ ↦ True)
      (fun N : ℕ ↦ Ioo (0 : ℝ) (1 / (N + 1 : ℝ))) := ⟨fun s ↦ by
    rw [mem_nhdsGT_iff_exists_Ioo_subset' one_pos]
    constructor
    · rintro ⟨u, hu, hus⟩
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hu
      exact ⟨N, trivial, (Ioo_subset_Ioo_right hN.le).trans hus⟩
    · rintro ⟨N, -, hNs⟩
      exact ⟨1 / (N + 1 : ℝ), div_pos zero_lt_one (by positivity), hNs⟩⟩
  rw [upperDensity1_def, hbasis.limsup_eq_iInf_iSup]
  simp only [iInf_true]
  refine iInf_congr fun N ↦ le_antisymm ?_ (iSup_le fun q ↦
    le_iSup₂ (f := fun r (_ : r ∈ Ioo (0 : ℝ) (1 / (N + 1 : ℝ))) ↦
      μ (Metric.ball x r) / ENNReal.ofReal (2 * r)) (q.1 : ℝ) q.2)
  refine iSup₂_le fun r hr ↦ le_of_forall_lt fun b hb ↦ ?_
  have h2r_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (2 * r) := ENNReal.ofReal_pos.mpr (by linarith [hr.1])
  have hbmul : b * ENNReal.ofReal (2 * r) < μ (Metric.ball x r) := by
    rwa [ENNReal.lt_div_iff_mul_lt (Or.inl h2r_pos.ne') (Or.inl ENNReal.ofReal_ne_top)] at hb
  have hcont : ContinuousAt (fun t : ℝ ↦ b * ENNReal.ofReal (2 * t)) r :=
    (ENNReal.continuous_const_mul (ne_top_of_lt hb)).continuousAt.comp
      (ENNReal.continuous_ofReal.continuousAt.comp
        (continuous_const.mul continuous_id).continuousAt)
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually (gt_mem_nhds hbmul))
  obtain ⟨q, hrq, hqu⟩ := exists_rat_btwn (lt_min hr.2 (lt_add_of_pos_right r hδ))
  have hq_mem : 0 < (q : ℝ) ∧ (q : ℝ) < 1 / (N + 1 : ℝ) :=
    ⟨hr.1.trans hrq, hqu.trans_le (min_le_left _ _)⟩
  have hq_dist : dist (q : ℝ) r < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hrq)]; linarith [hqu.trans_le (min_le_right _ _)]
  have hbq : b * ENNReal.ofReal (2 * (q : ℝ)) < μ (Metric.ball x q) :=
    (hδ_prop hq_dist).trans_le (measure_mono (Metric.ball_subset_ball hrq.le))
  have h2q_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (2 * (q : ℝ)) :=
    ENNReal.ofReal_pos.mpr (by linarith [hq_mem.1])
  have hltq := (ENNReal.lt_div_iff_mul_lt (Or.inl h2q_pos.ne')
    (Or.inl ENNReal.ofReal_ne_top)).mpr hbq
  exact hltq.trans_le
    (le_iSup (fun q' : {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) < 1 / (N + 1 : ℝ)} ↦
      μ (Metric.ball x q'.1) / ENNReal.ofReal (2 * (q'.1 : ℝ))) ⟨q, hq_mem⟩)

/-- The upper $1$-dimensional density $x \mapsto \Theta^{*1}(\mu, x)$ is Borel measurable for
every Borel measure $\mu$ on $\mathbb{R}^n$. -/
@[fun_prop]
theorem measurable_upperDensity1 (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    Measurable (upperDensity1 μ) := by
  have heq : upperDensity1 μ =
      fun x ↦ ⨅ (N : ℕ), ⨆ (q : {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) < 1 / (N + 1 : ℝ)}),
        μ (Metric.ball x q) / ENNReal.ofReal (2 * (q : ℝ)) :=
    funext (upperDensity1_eq_iInf_iSup_rat μ)
  rw [heq]
  refine Measurable.iInf fun N ↦ Measurable.iSup fun q ↦ ?_
  exact (lowerSemicontinuous_measure_ball μ q.1).measurable.div_const _

/-- The positive upper $1$-density support $S_\mu = \{x \mid \Theta^{*1}(\mu, x) > 0\}$ is Borel
measurable. -/
theorem measurableSet_densitySupport1 (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    MeasurableSet (densitySupport1 μ) :=
  measurableSet_lt measurable_const (measurable_upperDensity1 μ)

end UpperDensity

/-! ### Section 2: $\mathcal{H}^1$-Diffuseness and Countably $1$-Rectifiable Nullity -/

section Diffuseness

variable {n : ℕ}

/-- Every bounded-variation vector measure $F$ on $\mathbb{R}^n$ is $\mathcal{H}^1$-diffuse
outside its positive upper $1$-density support $S_{|F|}$. -/
theorem isH1Diffuse_restrict_compl_densitySupport1
    (F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) :
    IsH1Diffuse (F.restrict (densitySupport1 F.variation)ᶜ) := by
  rw [isH1Diffuse_def]
  intro B hB hH1
  have hS : MeasurableSet (densitySupport1 F.variation) :=
    measurableSet_densitySupport1 F.variation
  rw [VectorMeasure.variation_restrict hS.compl, Measure.restrict_apply hB]
  set A := B ∩ (densitySupport1 F.variation)ᶜ
  have hA_H1 : μH[1] A < ⊤ := by
    rw [← Measure.euclideanHausdorffMeasure_one]
    exact (measure_mono inter_subset_left).trans_lt hH1
  have hle : ∀ c : ℝ≥0∞, c ≠ 0 → c ≠ ⊤ → F.variation A ≤ 2 * c * μH[1] A := by
    intro c hc0 hctop
    have hball : ∀ x ∈ A, ∀ᶠ r in 𝓝[>] (0 : ℝ),
        F.variation (Metric.closedBall x r) ≤ c * ENNReal.ofReal (2 * r) ^ (1 : ℝ) := by
      intro x hx
      have hdens0 : upperDensity1 F.variation x = 0 :=
        nonpos_iff_eq_zero.mp (not_lt.mp hx.2)
      have hc2 : 0 < c / 2 := ENNReal.div_pos hc0 ENNReal.ofNat_ne_top
      have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
          F.variation (Metric.ball x r) / ENNReal.ofReal (2 * r) < c / 2 := by
        have hlt : limsup (fun r : ℝ ↦ F.variation (Metric.ball x r) / ENNReal.ofReal (2 * r))
            (𝓝[>] 0) < c / 2 := by
          rw [← upperDensity1_def, hdens0]; exact hc2
        exact eventually_lt_of_limsup_lt hlt (by isBoundedDefault)
      obtain ⟨δ, hδ, hδ_lt⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' one_pos).mp hev
      refine Filter.eventually_of_mem (Ioo_mem_nhdsGT (half_pos hδ)) fun r hr ↦ ?_
      have h2r_mem : 2 * r ∈ Ioo (0 : ℝ) δ := ⟨by linarith [hr.1], by linarith [hr.2]⟩
      have hlt := hδ_lt h2r_mem
      have h4r_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (2 * (2 * r)) :=
        ENNReal.ofReal_pos.mpr (by linarith [hr.1])
      have hmul : F.variation (Metric.ball x (2 * r)) ≤ c / 2 * ENNReal.ofReal (2 * (2 * r)) :=
        (ENNReal.div_le_iff_le_mul (Or.inl h4r_pos.ne') (Or.inl ENNReal.ofReal_ne_top)).mp hlt.le
      calc F.variation (Metric.closedBall x r)
          ≤ F.variation (Metric.ball x (2 * r)) :=
            measure_mono (Metric.closedBall_subset_ball (by linarith [hr.1]))
        _ ≤ c / 2 * ENNReal.ofReal (2 * (2 * r)) := hmul
        _ = c / 2 * (2 * ENNReal.ofReal (2 * r)) := by
            rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
        _ = (c / 2 * 2) * ENNReal.ofReal (2 * r) := by ring
        _ = c * ENNReal.ofReal (2 * r) ^ (1 : ℝ) := by
            rw [ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, ENNReal.rpow_one]
    have hcomp := Measure.measure_le_mul_hausdorffMeasure F.variation (d := 1) hc0 hctop hball
    simpa [ENNReal.rpow_one] using hcomp
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
  rw [zero_add]
  by_cases hA0 : μH[1] A = 0
  · have := hle 1 one_ne_zero ENNReal.one_ne_top
    rw [hA0, mul_zero] at this
    exact this.trans bot_le
  let c : ℝ≥0∞ := (ε : ℝ≥0∞) / (2 * μH[1] A)
  have h2H_ne_zero : 2 * μH[1] A ≠ 0 := mul_ne_zero two_ne_zero hA0
  have h2H_ne_top : 2 * μH[1] A ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hA_H1.ne
  have hc0 : c ≠ 0 := (ENNReal.div_pos (ENNReal.coe_ne_zero.mpr hε.ne') h2H_ne_top).ne'
  have hctop : c ≠ ⊤ := ENNReal.div_ne_top ENNReal.coe_ne_top h2H_ne_zero
  calc F.variation A ≤ 2 * c * μH[1] A := hle c hc0 hctop
    _ = c * (2 * μH[1] A) := by ring
    _ = (ε : ℝ≥0∞) := ENNReal.div_mul_cancel h2H_ne_zero h2H_ne_top

/-- Every $\mathcal{H}^1$-diffuse vector measure has zero total variation on every Borel countably
$1$-rectifiable subset of $\mathbb{R}^n$. -/
theorem IsH1Diffuse.variation_eq_zero_of_countablyRectifiable
    {F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    (hF : IsH1Diffuse F) {R : Set (EuclideanSpace ℝ (Fin n))} (hR : MeasurableSet R)
    (hrect : TauCeti.CountablyRectifiable 1 R) :
    F.variation R = 0 := by
  obtain ⟨G, hG_lip, hnull⟩ := hrect.exists_lipschitzWith_cover
  choose K hK using hG_lip
  let P : ℕ × ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun p ↦
    G p.1 '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (p.2 : ℝ)
  have hP_comp : ∀ p : ℕ × ℕ, IsCompact (P p) := fun p ↦
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) (p.2 : ℝ)).image (hK p.1).continuous
  have hP_H1 : ∀ p : ℕ × ℕ, μHE[1] (P p) < ⊤ := fun p ↦ by
    have hle := (hK p.1).lipschitzOnWith.euclideanHausdorffMeasure_image_le
      (s := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (p.2 : ℝ)) 1
    have hcb : μHE[1] (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (p.2 : ℝ)) < ⊤ := by
      rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume 1]
      exact measure_closedBall_lt_top
    exact hle.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hcb)
  have hP_var : ∀ p : ℕ × ℕ, F.variation (P p) = 0 := fun p ↦
    (isH1Diffuse_def F).mp hF (P p) (hP_comp p).isClosed.measurableSet (hP_H1 p)
  have hcov : (⋃ i : ℕ, range (G i)) = ⋃ p : ℕ × ℕ, P p := by
    ext y
    simp only [mem_iUnion, mem_range, P, mem_image, Prod.exists]
    constructor
    · rintro ⟨i, x, rfl⟩
      obtain ⟨m, hm⟩ := exists_nat_ge ‖x‖
      exact ⟨i, m, x, by simpa [Metric.mem_closedBall, dist_zero_right] using hm, rfl⟩
    · rintro ⟨i, _, x, _, rfl⟩
      exact ⟨i, x, rfl⟩
  have hrem_meas : MeasurableSet (R \ ⋃ p : ℕ × ℕ, P p) :=
    hR.diff (MeasurableSet.iUnion fun p ↦ (hP_comp p).isClosed.measurableSet)
  have hrem_H1 : μHE[1] (R \ ⋃ p : ℕ × ℕ, P p) < ⊤ := by
    rw [← hcov, hnull]
    exact ENNReal.zero_lt_top
  have hrem_var : F.variation (R \ ⋃ p : ℕ × ℕ, P p) = 0 :=
    (isH1Diffuse_def F).mp hF _ hrem_meas hrem_H1
  have hR_sub : R ⊆ (R \ ⋃ p : ℕ × ℕ, P p) ∪ ⋃ p : ℕ × ℕ, P p := subset_sdiff_union _ _
  exact measure_mono_null hR_sub
    (measure_union_null hrem_var (measure_iUnion_null hP_var))

/-- If $G$ is a bounded-variation $\mathcal{H}^1$-diffuse vector measure and $B \subseteq
\mathbb{R}^n$ is a Borel set on which $\Theta^{*1}(|G|, x) > 0$ everywhere, then
$\mathcal{H}^1(B) = 0$. -/
theorem hausdorffMeasure_eq_zero_of_isH1Diffuse_and_density_pos
    {G : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    [VectorMeasure.HasBoundedVariation G] (hG : IsH1Diffuse G)
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB : MeasurableSet B)
    (hpos : ∀ x ∈ B, 0 < upperDensity1 G.variation x) :
    μHE[1] B = 0 := by
  let A : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦
    B ∩ {x | (1 / (k + 1 : ℝ≥0∞)) < upperDensity1 G.variation x}
  have hB_eq : B = ⋃ k : ℕ, A k := by
    ext x; simp only [A, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    refine ⟨fun hx ↦ ?_, fun ⟨_, hx, _⟩ ↦ hx⟩
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt (hpos x hx).ne'
    exact ⟨k, hx, (by rw [one_div]; exact ENNReal.inv_le_inv.mpr (by norm_cast; omega) :
      (1 : ℝ≥0∞) / (k + 1 : ℝ≥0∞) ≤ (k : ℝ≥0∞)⁻¹).trans_lt hk⟩
  rw [hB_eq]
  refine measure_iUnion_null fun k ↦ ?_
  have hc_pos : (0 : ℝ≥0∞) < 1 / (k + 1 : ℝ≥0∞) := ENNReal.div_pos one_ne_zero (by finiteness)
  have hfreq : ∀ x ∈ A k, ∃ᶠ r in 𝓝[>] (0 : ℝ),
      (1 / (k + 1 : ℝ≥0∞)) * ENNReal.ofReal (2 * r) ^ (1 : ℝ) ≤
        G.variation (Metric.closedBall x r) := fun x hx ↦ by
    have hlt : 1 / (k + 1 : ℝ≥0∞) <
        limsup (fun r : ℝ ↦ G.variation (Metric.ball x r) / ENNReal.ofReal (2 * r)) (𝓝[>] 0) :=
      hx.2
    have hfreq' := frequently_lt_of_lt_limsup (by isBoundedDefault) hlt
    refine (hfreq'.and_eventually self_mem_nhdsWithin).mono fun r hr ↦ ?_
    have h2r_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (2 * r) :=
      ENNReal.ofReal_pos.mpr (by linarith [hr.2])
    rw [ENNReal.rpow_one]
    exact (((ENNReal.lt_div_iff_mul_lt (Or.inl h2r_pos.ne')
      (Or.inl ENNReal.ofReal_ne_top)).mp hr.1).le).trans
      (measure_mono Metric.ball_subset_closedBall)
  have hle := Measure.mul_hausdorffMeasure_le_measure G.variation zero_le_one hfreq
  have hAk_lt : μH[1] (A k) < ⊤ := by
    have hfin := hle.trans_lt (measure_lt_top G.variation (A k))
    rcases eq_or_ne (μH[1] (A k)) 0 with h0 | hne
    · simp [h0]
    · exact ((ENNReal.mul_lt_top_iff.mp hfin).resolve_right (by simp [hne])).2
  have hG_Ak : G.variation (A k) = 0 := (isH1Diffuse_def G).mp hG (A k)
    (hB.inter (measurableSet_lt measurable_const (measurable_upperDensity1 G.variation)))
    (by rwa [Measure.euclideanHausdorffMeasure_one])
  rw [hG_Ak, nonpos_iff_eq_zero, mul_eq_zero] at hle
  rw [Measure.euclideanHausdorffMeasure_one]
  exact hle.resolve_left hc_pos.ne'

/-- Under the hypotheses of `hausdorffMeasure_eq_zero_of_isH1Diffuse_and_density_pos`,
$|G|(B) = 0$ as well. -/
theorem variation_eq_zero_of_isH1Diffuse_and_density_pos
    {G : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    [VectorMeasure.HasBoundedVariation G] (hG : IsH1Diffuse G)
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB : MeasurableSet B)
    (hpos : ∀ x ∈ B, 0 < upperDensity1 G.variation x) :
    G.variation B = 0 := by
  have hH0 := hausdorffMeasure_eq_zero_of_isH1Diffuse_and_density_pos hG hB hpos
  exact (isH1Diffuse_def G).mp hG B hB (hH0.symm ▸ ENNReal.zero_lt_top)

end Diffuseness

end MeasureTheory
