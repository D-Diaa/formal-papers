module

public import PaperLib.MeasureTheory.Measure.LocalSignedBlowup
public import PaperLib.MeasureTheory.Measure.VagueCompactness
public import Mathlib.Topology.MetricSpace.ProperSpace

import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# Local Weak* Convergence, Metrization, and Precompactness for Locally Finite Signed Measures

Develops sequential local weak* convergence (`MeasureTheory.TendstoLocalSignedWeak`) of locally
finite signed measures (`MeasureTheory.LocalSignedMeasure`) against compactly supported continuous
test functions `C_c(X, ℝ)`, establishes algebraic and affine blow-up continuity (including varying
centers and scales), constructs the countable weak* metric `MeasureTheory.localSignedWeakDist`
with uniqueness of limits and metrization on locally total-variation bounded sets, and proves
local weak* sequential precompactness on proper metric Borel spaces.

## Main declarations

- **Local weak* convergence and continuity**: `MeasureTheory.TendstoLocalSignedWeak`,
  `MeasureTheory.tendstoLocalSignedWeak_def`, `MeasureTheory.tendstoLocalSignedWeak_iff`,
  `MeasureTheory.TendstoLocalSignedWeak.const`, `MeasureTheory.TendstoLocalSignedWeak.comp`,
  `MeasureTheory.TendstoLocalSignedWeak.neg`, `MeasureTheory.TendstoLocalSignedWeak.smul`,
  `MeasureTheory.TendstoLocalSignedWeak.smul_seq`, `MeasureTheory.TendstoLocalSignedWeak.add`,
  `MeasureTheory.TendstoLocalSignedWeak.sub`, `MeasureTheory.TendstoLocalSignedWeak.blowUp`,
  `MeasureTheory.TendstoLocalSignedWeak.blowUp_seq`,
  `MeasureTheory.TendstoLocalSignedWeak.unique`.
- **Countable weak* metric and metrization**: `MeasureTheory.localSignedWeakTest`,
  `MeasureTheory.localSignedWeakDist`, `MeasureTheory.localSignedWeakDist_def`,
  `MeasureTheory.localSignedWeakDist_nonneg`, `MeasureTheory.localSignedWeakDist_self`,
  `MeasureTheory.localSignedWeakDist_comm`, `MeasureTheory.localSignedWeakDist_triangle`,
  `MeasureTheory.localSignedWeakDist_eq_zero_iff`,
  `MeasureTheory.tendsto_localSignedWeakDist_of_tendstoLocalSignedWeak`,
  `MeasureTheory.tendsto_localSignedWeakDist_of_tendstoLocalSignedWeak_pair`,
  `MeasureTheory.tendstoLocalSignedWeak_iff_tendsto_localSignedWeakDist_of_bdd`.
- **Sequential precompactness**: `MeasureTheory.exists_subseq_tendstoLocalSignedWeak`.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ENNReal NNReal Topology CompactlySupported

namespace MeasureTheory

/-! ### 1. Local weak* convergence, algebraic operations, and blow-up continuity -/

section LocalWeakConvergence

variable {X : Type*} [TopologicalSpace X] [Bornology X] [MeasurableSpace X]

/-- Sequential local weak* convergence of locally finite signed measures against `C_c(X, ℝ)`. -/
def TendstoLocalSignedWeak (μs : ℕ → LocalSignedMeasure X) (μ : LocalSignedMeasure X) : Prop :=
  ∀ f : C_c(X, ℝ), Tendsto (fun i ↦ (μs i).integral f) atTop (𝓝 (μ.integral f))

/-- Definitional unfolding of `MeasureTheory.TendstoLocalSignedWeak`. -/
lemma tendstoLocalSignedWeak_def (μs : ℕ → LocalSignedMeasure X) (μ : LocalSignedMeasure X) :
    TendstoLocalSignedWeak μs μ =
      ∀ f : C_c(X, ℝ), Tendsto (fun i ↦ (μs i).integral f) atTop (𝓝 (μ.integral f)) := by rfl

/-- Characterization of sequential local weak* convergence by integrals against `C_c(X, ℝ)`. -/
@[simp, grind =]
lemma tendstoLocalSignedWeak_iff {μs : ℕ → LocalSignedMeasure X}
    {μ : LocalSignedMeasure X} : TendstoLocalSignedWeak μs μ ↔
      ∀ f : C_c(X, ℝ), Tendsto (fun i ↦ (μs i).integral f) atTop (𝓝 (μ.integral f)) := Iff.rfl

/-- Constant sequences converge locally weak* to their constant value. -/
lemma TendstoLocalSignedWeak.const (μ : LocalSignedMeasure X) :
    TendstoLocalSignedWeak (fun _ ↦ μ) μ := fun _ ↦ tendsto_const_nhds

/-- Reindexing along a sequence tending to `atTop` preserves local weak* convergence. -/
lemma TendstoLocalSignedWeak.comp {μs : ℕ → LocalSignedMeasure X} {μ : LocalSignedMeasure X}
    (h : TendstoLocalSignedWeak μs μ) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    TendstoLocalSignedWeak (μs ∘ φ) μ := fun f ↦ (h f).comp hφ

end LocalWeakConvergence

section LocalWeakAlgebra

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Local weak* convergence is compatible with negation. -/
lemma TendstoLocalSignedWeak.neg {μs : ℕ → LocalSignedMeasure X} {μ : LocalSignedMeasure X}
    (h : TendstoLocalSignedWeak μs μ) : TendstoLocalSignedWeak (fun i ↦ -(μs i)) (-μ) :=
  fun f ↦ by simpa only [LocalSignedMeasure.integral_neg_left] using (h f).neg

/-- Local weak* convergence is compatible with multiplication by a fixed real scalar. -/
lemma TendstoLocalSignedWeak.smul {μs : ℕ → LocalSignedMeasure X} {μ : LocalSignedMeasure X}
    (h : TendstoLocalSignedWeak μs μ) (c : ℝ) :
    TendstoLocalSignedWeak (fun i ↦ c • μs i) (c • μ) :=
  fun f ↦ by simpa only [LocalSignedMeasure.integral_smul_left] using tendsto_const_nhds.mul (h f)

/-- Local weak* convergence is compatible with multiplication by a convergent scalar sequence. -/
lemma TendstoLocalSignedWeak.smul_seq {cs : ℕ → ℝ} {c : ℝ} (hc : Tendsto cs atTop (𝓝 c))
    {μs : ℕ → LocalSignedMeasure X} {μ : LocalSignedMeasure X}
    (hμ : TendstoLocalSignedWeak μs μ) :
    TendstoLocalSignedWeak (fun i ↦ cs i • μs i) (c • μ) :=
  fun f ↦ by simpa only [LocalSignedMeasure.integral_smul_left] using hc.mul (hμ f)

/-- Additivity of local weak* convergence. -/
lemma TendstoLocalSignedWeak.add [OpensMeasurableSpace X]
    {μs νs : ℕ → LocalSignedMeasure X} {μ ν : LocalSignedMeasure X}
    (hμ : TendstoLocalSignedWeak μs μ) (hν : TendstoLocalSignedWeak νs ν) :
    TendstoLocalSignedWeak (fun i ↦ μs i + νs i) (μ + ν) := fun f ↦ by
  simpa only [LocalSignedMeasure.integral_compactlySupported_add] using (hμ f).add (hν f)

/-- Subtractivity of local weak* convergence. -/
lemma TendstoLocalSignedWeak.sub [OpensMeasurableSpace X]
    {μs νs : ℕ → LocalSignedMeasure X} {μ ν : LocalSignedMeasure X}
    (hμ : TendstoLocalSignedWeak μs μ) (hν : TendstoLocalSignedWeak νs ν) :
    TendstoLocalSignedWeak (fun i ↦ μs i - νs i) (μ - ν) := fun f ↦ by
  simpa only [LocalSignedMeasure.integral_compactlySupported_sub] using (hμ f).sub (hν f)

end LocalWeakAlgebra

section LocalWeakBlowUp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Continuity of affine blow-up at a fixed center and scale under local weak* convergence. -/
lemma TendstoLocalSignedWeak.blowUp {μs : ℕ → LocalSignedMeasure E} {μ : LocalSignedMeasure E}
    (h : TendstoLocalSignedWeak μs μ) (x : E) (r : ℝ) :
    TendstoLocalSignedWeak (fun i ↦ LocalSignedMeasure.blowUp x r (μs i))
      (LocalSignedMeasure.blowUp x r μ) := by
  by_cases hr : r = 0
  · subst hr; simpa only [LocalSignedMeasure.blowUp_r_zero] using TendstoLocalSignedWeak.const 0
  · intro f
    let e := LocalSignedMeasure.affineBlowUpHomeomorph x hr
    let g : C_c(E, ℝ) :=
      ⟨f.toContinuousMap.comp ⟨e, e.continuous⟩, f.hasCompactSupport.comp_homeomorph e⟩
    have hg_eq : ∀ z : E, g z = f (affineBlowUp x r z) := fun z ↦ by
      change f (e z) = _; rw [LocalSignedMeasure.affineBlowUpHomeomorph_apply]
    have hg_int : ∀ ν : LocalSignedMeasure E,
        (LocalSignedMeasure.blowUp x r ν).integral f = ν.integral g := fun ν ↦ by
      rw [LocalSignedMeasure.blowUp_integral x hr]
      simp_rw [← hg_eq]
    simpa only [hg_int] using h g

/-- Continuity of affine blow-ups along convergent centers `yᵢ → y` and scales `rᵢ → r ≠ 0`
for locally total-variation bounded sequences on proper normed Borel spaces. -/
theorem TendstoLocalSignedWeak.blowUp_seq [ProperSpace E]
    {ys : ℕ → E} {y : E} (hys : Tendsto ys atTop (𝓝 y))
    {rs : ℕ → ℝ} {r : ℝ} (hrs : Tendsto rs atTop (𝓝 r)) (hr : r ≠ 0)
    {μs : ℕ → LocalSignedMeasure E} {μ : LocalSignedMeasure E}
    (hμ : TendstoLocalSignedWeak μs μ)
    (hbdd : ∀ R : ℝ, 0 < R → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ i, (μs i).totalVariation (Metric.closedBall (0 : E) R) ≤ C) :
    TendstoLocalSignedWeak (fun i ↦ LocalSignedMeasure.blowUp (ys i) (rs i) (μs i))
      (LocalSignedMeasure.blowUp y r μ) := by
  intro f
  let e := LocalSignedMeasure.affineBlowUpHomeomorph y hr
  let g : C_c(E, ℝ) :=
    ⟨f.toContinuousMap.comp ⟨e, e.continuous⟩, f.hasCompactSupport.comp_homeomorph e⟩
  have hg_eq : ∀ z : E, g z = f (affineBlowUp y r z) := fun z ↦ by
    change f (e z) = _; rw [LocalSignedMeasure.affineBlowUpHomeomorph_apply]
  have hg_int : ∀ ν : LocalSignedMeasure E,
      (LocalSignedMeasure.blowUp y r ν).integral f = ν.integral g := fun ν ↦ by
    rw [LocalSignedMeasure.blowUp_integral y hr]
    simp_rw [← hg_eq]
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_subset_closedBall (0 : E) |>.mp f.hasCompactSupport.isBounded
  let R₁ : ℝ := max R₀ 0
  have hR₁_nn : 0 ≤ R₁ := le_max_right _ _
  have hf_supp : tsupport (f : E → ℝ) ⊆ Metric.closedBall (0 : E) R₁ :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  let R : ℝ := 2 * |r| * R₁ + ‖y‖ + 1
  have hR_pos : 0 < R := by positivity
  let K : Set E := Metric.closedBall (0 : E) R
  have hK_comp : IsCompact K := isCompact_closedBall (0 : E) R
  have hvanish : ∀ (x : E) (s : ℝ), s ≠ 0 → ‖x‖ ≤ ‖y‖ + 1 → |s| ≤ 2 * |r| →
      ∀ z ∉ K, f (affineBlowUp x s z) = 0 := fun x s hs hx_le hs_le z hzK ↦ by
    have hzR : R < ‖z‖ := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hzK
    have hzx : 2 * |r| * R₁ < ‖z - x‖ := by
      have htri : ‖z‖ ≤ ‖z - x‖ + ‖x‖ := by
        simpa [sub_add_cancel] using norm_add_le (z - x) x
      linarith
    have hs_pos : 0 < |s| := abs_pos.mpr hs
    have hR₁_lt : R₁ < ‖affineBlowUp x s z‖ := by
      rw [affineBlowUp_apply, norm_smul, Real.norm_eq_abs, abs_inv]
      refine (lt_inv_mul_iff₀ hs_pos).mpr ?_
      exact (mul_le_mul_of_nonneg_right hs_le hR₁_nn).trans_lt (by linarith)
    refine image_eq_zero_of_notMem_tsupport fun hm ↦ ?_
    have hmem := hf_supp hm
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    linarith
  obtain ⟨C, hC_top, hC⟩ := hbdd R hR_pos
  let M : ℝ := C.toReal + 1
  have hM_pos : 0 < M := by positivity
  let B : ℝ := R + ‖y‖ + 1
  have hB_pos : 0 < B := by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / (2 * M)
  have hδ_pos : 0 < δ := by positivity
  have hδM : δ * M = ε / 2 := by dsimp only [δ]; field_simp
  obtain ⟨η, hη_pos, hf_unif⟩ := Metric.uniformContinuous_iff.mp
    (CompactlySupportedContinuousMapClass.uniformContinuous f) δ hδ_pos
  have hev_y1 : ∀ᶠ i in atTop, dist (ys i) y < 1 :=
    Metric.tendsto_nhds.mp hys 1 zero_lt_one
  have hev_r1 : ∀ᶠ i in atTop, dist (rs i) r < |r| / 2 :=
    Metric.tendsto_nhds.mp hrs (|r| / 2) (by positivity)
  have hev_rinv : ∀ᶠ i in atTop, dist ((rs i)⁻¹) r⁻¹ < η / (2 * B) :=
    Metric.tendsto_nhds.mp (hrs.inv₀ hr) (η / (2 * B)) (by positivity)
  have hev_y2 : ∀ᶠ i in atTop, dist (ys i) y < η / (2 * (|r⁻¹| + 1)) :=
    Metric.tendsto_nhds.mp hys (η / (2 * (|r⁻¹| + 1))) (by positivity)
  have hev_g : ∀ᶠ i in atTop, dist ((μs i).integral g) (μ.integral g) < ε / 2 :=
    Metric.tendsto_nhds.mp (hμ g) (ε / 2) (half_pos hε)
  have hev_all : ∀ᶠ i in atTop,
      dist ((LocalSignedMeasure.blowUp (ys i) (rs i) (μs i)).integral f)
        ((LocalSignedMeasure.blowUp y r μ).integral f) < ε := by
    filter_upwards [hev_y1, hev_r1, hev_rinv, hev_y2, hev_g] with i hy1 hr1 hri hy2 hg
    have hys_norm : ‖ys i‖ ≤ ‖y‖ + 1 := by
      have h1 : ‖ys i‖ ≤ ‖ys i - y‖ + ‖y‖ := by
        simpa [sub_add_cancel] using norm_add_le (ys i - y) y
      have h2 : ‖ys i - y‖ < 1 := by simpa [dist_eq_norm] using hy1
      linarith
    have hrs_abs_gt : |r| / 2 < |rs i| := by
      have h1 : |r| - |rs i| ≤ |r - rs i| := abs_sub_abs_le_abs_sub r (rs i)
      have h2 : |r - rs i| < |r| / 2 := by simpa [Real.dist_eq, abs_sub_comm] using hr1
      linarith
    have hrs_ne : rs i ≠ 0 := abs_pos.mp ((by positivity : (0 : ℝ) < |r| / 2).trans hrs_abs_gt)
    have hrs_abs_le : |rs i| ≤ 2 * |r| := by
      have h1 : |rs i| ≤ |rs i - r| + |r| := by
        simpa [sub_add_cancel] using abs_add_le (rs i - r) r
      have h2 : |rs i - r| < |r| / 2 := by simpa [Real.dist_eq] using hr1
      linarith
    let ei := LocalSignedMeasure.affineBlowUpHomeomorph (ys i) hrs_ne
    let gi : C_c(E, ℝ) :=
      ⟨f.toContinuousMap.comp ⟨ei, ei.continuous⟩, f.hasCompactSupport.comp_homeomorph ei⟩
    have hgi_eq : ∀ z : E, gi z = f (affineBlowUp (ys i) (rs i) z) := fun z ↦ by
      change f (ei z) = _; rw [LocalSignedMeasure.affineBlowUpHomeomorph_apply]
    have hgi_int : (LocalSignedMeasure.blowUp (ys i) (rs i) (μs i)).integral f =
        (μs i).integral gi := by
      rw [LocalSignedMeasure.blowUp_integral (ys i) hrs_ne]
      simp_rw [← hgi_eq]
    have hdiff_pt : ∀ z : E, (gi - g : C_c(E, ℝ)) z =
        f (affineBlowUp (ys i) (rs i) z) - f (affineBlowUp y r z) := fun z ↦ by
      change gi z - g z = _; rw [hgi_eq, hg_eq]
    have hsupp_diff : tsupport (⇑(gi - g) : E → ℝ) ⊆ K := by
      refine closure_minimal (fun z hz ↦ by_contra fun hzK ↦ hz ?_) Metric.isClosed_closedBall
      rw [hdiff_pt, hvanish (ys i) (rs i) hrs_ne hys_norm hrs_abs_le z hzK,
        hvanish y r hr (by linarith) (by linarith [abs_nonneg r]) z hzK, sub_zero]
    have hunif_diff : ∀ z : E, |(gi - g : C_c(E, ℝ)) z| ≤ δ := fun z ↦ by
      rw [hdiff_pt]
      by_cases hzK : z ∈ K
      · have hz_norm : ‖z‖ ≤ R := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hzK
        have hdiff_eq : affineBlowUp (ys i) (rs i) z - affineBlowUp y r z =
            ((rs i)⁻¹ - r⁻¹) • (z - ys i) + r⁻¹ • (y - ys i) := by
          simp only [affineBlowUp_apply, sub_smul, smul_sub]; abel
        have hdist_ab : dist (affineBlowUp (ys i) (rs i) z) (affineBlowUp y r z) < η := by
          rw [dist_eq_norm, hdiff_eq]
          have h1 : ‖((rs i)⁻¹ - r⁻¹) • (z - ys i) + r⁻¹ • (y - ys i)‖ ≤
              |(rs i)⁻¹ - r⁻¹| * ‖z - ys i‖ + |r⁻¹| * ‖y - ys i‖ := by
            refine (norm_add_le _ _).trans ?_
            simp only [norm_smul, Real.norm_eq_abs, le_rfl]
          have h2 : ‖z - ys i‖ ≤ B := (norm_sub_le z (ys i)).trans (by linarith)
          have h3 : |(rs i)⁻¹ - r⁻¹| < η / (2 * B) := by simpa [Real.dist_eq] using hri
          have h4 : ‖y - ys i‖ < η / (2 * (|r⁻¹| + 1)) := by
            simpa [dist_eq_norm, norm_sub_rev] using hy2
          have ht1 : |(rs i)⁻¹ - r⁻¹| * ‖z - ys i‖ < η / 2 := by
            calc |(rs i)⁻¹ - r⁻¹| * ‖z - ys i‖
                ≤ |(rs i)⁻¹ - r⁻¹| * B := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
              _ < (η / (2 * B)) * B := mul_lt_mul_of_pos_right h3 hB_pos
              _ = η / 2 := by field_simp
          have ht2 : |r⁻¹| * ‖y - ys i‖ < η / 2 := by
            calc |r⁻¹| * ‖y - ys i‖
                ≤ (|r⁻¹| + 1) * ‖y - ys i‖ :=
                  mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
              _ < (|r⁻¹| + 1) * (η / (2 * (|r⁻¹| + 1))) :=
                  mul_lt_mul_of_pos_left h4 (by positivity)
              _ = η / 2 := by field_simp
          linarith
        exact (hf_unif hdist_ab).le
      · rw [hvanish (ys i) (rs i) hrs_ne hys_norm hrs_abs_le z hzK,
          hvanish y r hr (by linarith) (by linarith [abs_nonneg r]) z hzK, sub_zero, abs_zero]
        exact hδ_pos.le
    have hfirst : |(μs i).integral gi - (μs i).integral g| ≤ ε / 2 := by
      have hsub_int : (μs i).integral gi - (μs i).integral g =
          (μs i).integral (gi - g : C_c(E, ℝ)) := by
        rw [← (μs i).toLinearMap_apply gi, ← (μs i).toLinearMap_apply g, ← map_sub,
          (μs i).toLinearMap_apply]
      rw [hsub_int]
      refine ((μs i).abs_integral_compactlySupported_le hK_comp (gi - g) hsupp_diff
        hunif_diff).trans ?_
      have htv_le : (μs i).totalVariation.real K ≤ M :=
        (ENNReal.toReal_mono hC_top (hC i)).trans (le_add_of_nonneg_right zero_le_one)
      exact (mul_le_mul_of_nonneg_left htv_le hδ_pos.le).trans_eq hδM
    have hsecond : |(μs i).integral g - μ.integral g| < ε / 2 := by
      simpa [Real.dist_eq] using hg
    rw [Real.dist_eq, hgi_int, hg_int μ]
    exact (abs_sub_le ((μs i).integral gi) ((μs i).integral g) (μ.integral g)).trans_lt
      (by linarith)
  exact eventually_atTop.mp hev_all

end LocalWeakBlowUp

/-! ### 2. Countable weak* distance and metrization on locally bounded sets -/

section Metrization

/-- Chosen countable uniformly dense test sequence in `C_c(X, ℝ)`. -/
def localSignedWeakTest (X : Type*) [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X] : ℕ → C_c(X, ℝ) :=
  Classical.choose (exists_countable_dense_compactlySupported (α := X))

private lemma localSignedWeakTest_spec {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X] (f : C_c(X, ℝ)) :
    ∃ K : Set X, IsCompact K ∧ tsupport (f : X → ℝ) ⊆ K ∧
      ∀ ε > 0, ∃ k : ℕ, tsupport (localSignedWeakTest X k : X → ℝ) ⊆ K ∧
        ∀ x : X, |f x - localSignedWeakTest X k x| ≤ ε :=
  Classical.choose_spec (exists_countable_dense_compactlySupported (α := X)) f

private lemma tsupport_sub_subset {X : Type*} [TopologicalSpace X] {f₁ f₂ : C_c(X, ℝ)}
    {K : Set X} (h₁ : tsupport (f₁ : X → ℝ) ⊆ K) (h₂ : tsupport (f₂ : X → ℝ) ⊆ K) :
    tsupport (⇑(f₁ - f₂) : X → ℝ) ⊆ K :=
  (tsupport_sub (f₁ : X → ℝ) (f₂ : X → ℝ)).trans (union_subset h₁ h₂)

section DistCore

variable {X : Type*} [MetricSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X]

/-- Countable weak* distance on `LocalSignedMeasure X` built from `localSignedWeakTest X`. -/
def localSignedWeakDist (μ ν : LocalSignedMeasure X) : ℝ :=
  ∑' k : ℕ, (1 / 2 : ℝ) ^ k *
    min 1 |μ.integral (localSignedWeakTest X k) - ν.integral (localSignedWeakTest X k)|

/-- Definitional unfolding of `MeasureTheory.localSignedWeakDist`. -/
lemma localSignedWeakDist_def (μ ν : LocalSignedMeasure X) :
    localSignedWeakDist μ ν = ∑' k : ℕ, (1 / 2 : ℝ) ^ k *
      min 1 |μ.integral (localSignedWeakTest X k) - ν.integral (localSignedWeakTest X k)| := by
  rfl

private lemma summable_localSignedWeakDist (μ ν : LocalSignedMeasure X) :
    Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ k *
      min 1 |μ.integral (localSignedWeakTest X k) - ν.integral (localSignedWeakTest X k)| :=
  Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (by positivity) (le_min zero_le_one (abs_nonneg _)))
    (fun _ ↦ mul_le_of_le_one_right (by positivity) (min_le_left _ _)) summable_geometric_two

/-- Nonnegativity of `MeasureTheory.localSignedWeakDist`. -/
theorem localSignedWeakDist_nonneg (μ ν : LocalSignedMeasure X) : 0 ≤ localSignedWeakDist μ ν :=
  tsum_nonneg fun _ ↦ mul_nonneg (by positivity) (le_min zero_le_one (abs_nonneg _))

/-- Zero self-distance for `MeasureTheory.localSignedWeakDist`. -/
@[simp, grind =] theorem localSignedWeakDist_self (μ : LocalSignedMeasure X) :
    localSignedWeakDist μ μ = 0 := by simp [localSignedWeakDist_def]

/-- Symmetry of `MeasureTheory.localSignedWeakDist`. -/
theorem localSignedWeakDist_comm (μ ν : LocalSignedMeasure X) :
    localSignedWeakDist μ ν = localSignedWeakDist ν μ := by
  simp only [localSignedWeakDist_def, abs_sub_comm]

private lemma min_one_add_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    min 1 (u + v) ≤ min 1 u + min 1 v := by
  rcases le_total 1 u with hu1 | hu1 <;> rcases le_total 1 v with hv1 | hv1
  · rw [min_eq_left hu1, min_eq_left hv1]; exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_left hu1, min_eq_right hv1]; exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_right hu1, min_eq_left hv1]; exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_right hu1, min_eq_right hv1]; exact min_le_right _ _

omit [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] in
private lemma min_one_abs_sub_le (a b c : ℝ) :
    min 1 |a - c| ≤ min 1 |a - b| + min 1 |b - c| :=
  (min_le_min_left 1 (abs_sub_le a b c)).trans (min_one_add_le (abs_nonneg _) (abs_nonneg _))

/-- Triangle inequality for `MeasureTheory.localSignedWeakDist`. -/
theorem localSignedWeakDist_triangle (μ ν ρ : LocalSignedMeasure X) :
    localSignedWeakDist μ ρ ≤ localSignedWeakDist μ ν + localSignedWeakDist ν ρ := by
  rw [localSignedWeakDist_def, localSignedWeakDist_def, localSignedWeakDist_def,
    ← (summable_localSignedWeakDist μ ν).tsum_add (summable_localSignedWeakDist ν ρ)]
  refine (summable_localSignedWeakDist μ ρ).tsum_le_tsum (fun k ↦ ?_)
    ((summable_localSignedWeakDist μ ν).add (summable_localSignedWeakDist ν ρ))
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (min_one_abs_sub_le _ _ _) (by positivity)

/-- Local weak* convergence unconditionally implies convergence in `localSignedWeakDist`. -/
theorem tendsto_localSignedWeakDist_of_tendstoLocalSignedWeak
    {μs : ℕ → LocalSignedMeasure X} {μ : LocalSignedMeasure X} (h : TendstoLocalSignedWeak μs μ) :
    Tendsto (fun i ↦ localSignedWeakDist (μs i) μ) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have htail : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + N)) atTop (𝓝 0) := by
    have hsum : (fun N : ℕ ↦ ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + N)) = fun N ↦ (1 / 2 : ℝ) ^ N * 2 := by
      ext N; simp_rw [add_comm _ N, pow_add, tsum_mul_left, tsum_geometric_two]
    rw [hsum]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (2 : ℝ)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htail (ε / 2) (half_pos hε)
  have hN_lt : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + N)) < ε / 2 := by
    have ht := hN N le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity)] at ht
  have hterm : ∀ k : Fin N, ∃ M_k : ℕ, ∀ i ≥ M_k, (1 / 2 : ℝ) ^ (k : ℕ) *
      min 1 |(μs i).integral (localSignedWeakTest X k) - μ.integral (localSignedWeakTest X k)| <
        ε / (2 * (N + 1 : ℝ)) := fun k ↦ by
    have h0 : Tendsto (fun i ↦ |(μs i).integral (localSignedWeakTest X k) -
        μ.integral (localSignedWeakTest X k)|) atTop (𝓝 0) := by
      simpa [Real.dist_eq] using tendsto_iff_dist_tendsto_zero.mp (h (localSignedWeakTest X k))
    have hconv : Tendsto (fun i ↦ (1 / 2 : ℝ) ^ (k : ℕ) * min 1
        |(μs i).integral (localSignedWeakTest X k) - μ.integral (localSignedWeakTest X k)|)
        atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul ((tendsto_const_nhds (x := (1 : ℝ))).min h0)
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hconv (ε / (2 * (N + 1 : ℝ))) (by positivity)
    refine ⟨M, fun i hi ↦ ?_⟩
    have hd := hM i hi
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
      (le_min zero_le_one (abs_nonneg _)))] at hd
  choose M hM using hterm
  refine ⟨Finset.univ.sup M, fun i hi ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (localSignedWeakDist_nonneg _ _),
    localSignedWeakDist_def, ← (summable_localSignedWeakDist (μs i) μ).sum_add_tsum_nat_add N]
  have hhead : ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k *
      min 1 |(μs i).integral (localSignedWeakTest X k) - μ.integral (localSignedWeakTest X k)| <
      ε / 2 := by
    refine (Finset.sum_le_sum fun k hk ↦ (hM ⟨k, Finset.mem_range.mp hk⟩ i
      (le_trans (Finset.le_sup (Finset.mem_univ (⟨k, Finset.mem_range.mp hk⟩ : Fin N)))
        hi)).le).trans_lt ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_assoc',
      div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have htail_le : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + N) * min 1
      |(μs i).integral (localSignedWeakTest X (k + N)) -
        μ.integral (localSignedWeakTest X (k + N))| ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + N) :=
    Summable.tsum_le_tsum (fun _ ↦ mul_le_of_le_one_right (by positivity) (min_le_left _ _))
      ((summable_localSignedWeakDist (μs i) μ).comp_injective (add_left_injective N))
      (summable_geometric_two.comp_injective (add_left_injective N))
  linarith

/-- Joint local weak* convergence of a pair of sequences implies convergence of their
`localSignedWeakDist` distances to the distance between the limits. -/
theorem tendsto_localSignedWeakDist_of_tendstoLocalSignedWeak_pair
    {μs νs : ℕ → LocalSignedMeasure X} {μ ν : LocalSignedMeasure X}
    (hμ : TendstoLocalSignedWeak μs μ) (hν : TendstoLocalSignedWeak νs ν) :
    Tendsto (fun i ↦ localSignedWeakDist (μs i) (νs i)) atTop (𝓝 (localSignedWeakDist μ ν)) := by
  have hμd := tendsto_localSignedWeakDist_of_tendstoLocalSignedWeak hμ
  have hνd := tendsto_localSignedWeakDist_of_tendstoLocalSignedWeak hν
  have hbound : ∀ i : ℕ, dist (localSignedWeakDist (μs i) (νs i)) (localSignedWeakDist μ ν) ≤
      localSignedWeakDist (μs i) μ + localSignedWeakDist (νs i) ν := fun i ↦ by
    have h1 : localSignedWeakDist (μs i) (νs i) ≤
        localSignedWeakDist (μs i) μ + (localSignedWeakDist μ ν + localSignedWeakDist (νs i) ν) :=
      (localSignedWeakDist_triangle (μs i) μ (νs i)).trans
        (add_le_add le_rfl ((localSignedWeakDist_triangle μ ν (νs i)).trans
          (by rw [localSignedWeakDist_comm ν (νs i)])))
    have h2 : localSignedWeakDist μ ν ≤
        localSignedWeakDist (μs i) μ +
          (localSignedWeakDist (μs i) (νs i) + localSignedWeakDist (νs i) ν) := by
      have htri := (localSignedWeakDist_triangle μ (μs i) ν).trans
        (add_le_add le_rfl (localSignedWeakDist_triangle (μs i) (νs i) ν))
      rwa [localSignedWeakDist_comm μ (μs i)] at htri
    rw [Real.dist_eq, abs_sub_le_iff]
    exact ⟨by linarith, by linarith⟩
  exact tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ dist_nonneg) hbound (by simpa using hμd.add hνd))

private lemma abs_integral_sub_weakTest_le [OpensMeasurableSpace X] (μ : LocalSignedMeasure X)
    {f : C_c(X, ℝ)} {K : Set X} (hK : IsCompact K) (hfK : tsupport (f : X → ℝ) ⊆ K) {k : ℕ}
    (hkK : tsupport (localSignedWeakTest X k : X → ℝ) ⊆ K) {ε : ℝ}
    (hk_unif : ∀ x : X, |f x - localSignedWeakTest X k x| ≤ ε) :
    |μ.integral f - μ.integral (localSignedWeakTest X k)| ≤ ε * μ.totalVariation.real K := by
  rw [← μ.toLinearMap_apply f, ← μ.toLinearMap_apply (localSignedWeakTest X k), ← map_sub,
    μ.toLinearMap_apply]
  exact μ.abs_integral_compactlySupported_le hK (f - localSignedWeakTest X k)
    (tsupport_sub_subset hfK hkK) hk_unif

/-- Metrization of local weak* convergence on locally total-variation bounded sequences. -/
theorem tendstoLocalSignedWeak_iff_tendsto_localSignedWeakDist_of_bdd [OpensMeasurableSpace X]
    (x₀ : X) {μs : ℕ → LocalSignedMeasure X} {μ : LocalSignedMeasure X}
    (hbdd : ∀ R : ℝ, 0 < R → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ i, (μs i).totalVariation (Metric.closedBall x₀ R) ≤ C) :
    TendstoLocalSignedWeak μs μ ↔ Tendsto (fun i ↦ localSignedWeakDist (μs i) μ) atTop (𝓝 0) := by
  refine ⟨tendsto_localSignedWeakDist_of_tendstoLocalSignedWeak, fun hdist f ↦ ?_⟩
  obtain ⟨K, hK_comp, hfK, happrox⟩ := localSignedWeakTest_spec f
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_subset_closedBall x₀ |>.mp hK_comp.isBounded
  have hKR : K ⊆ Metric.closedBall x₀ (max R₀ 1) :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨C, hC_top, hC⟩ := hbdd (max R₀ 1) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  rw [Metric.tendsto_atTop]; intro ε hε
  let M : ℝ := max C.toReal (μ.totalVariation.real K) + 1; have hM : 0 < M := by positivity
  let δ : ℝ := ε / (3 * M); have hδ : 0 < δ := div_pos hε (by positivity)
  have hδM : δ * M = ε / 3 := by dsimp only [δ]; field_simp
  obtain ⟨k, hkK, hk_unif⟩ := happrox δ hδ
  let η : ℝ := (1 / 2 : ℝ) ^ k * min 1 (ε / 3)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdist η
    (mul_pos (by positivity) (lt_min zero_lt_one (by positivity)))
  refine ⟨N, fun i hi ↦ ?_⟩
  have h1 : |(μs i).integral f - (μs i).integral (localSignedWeakTest X k)| ≤ ε / 3 :=
    (abs_integral_sub_weakTest_le (μs i) hK_comp hfK hkK hk_unif).trans <|
      (mul_le_mul_of_nonneg_left
        ((ENNReal.toReal_mono hC_top ((measure_mono hKR).trans (hC i))).trans
          ((le_max_left C.toReal (μ.totalVariation.real K)).trans
            (le_add_of_nonneg_right zero_le_one))) hδ.le).trans_eq hδM
  have h2 : |μ.integral f - μ.integral (localSignedWeakTest X k)| ≤ ε / 3 :=
    (abs_integral_sub_weakTest_le μ hK_comp hfK hkK hk_unif).trans <|
      (mul_le_mul_of_nonneg_left ((le_max_right C.toReal (μ.totalVariation.real K)).trans
        (le_add_of_nonneg_right zero_le_one)) hδ.le).trans_eq hδM
  have h3 : |(μs i).integral (localSignedWeakTest X k) -
      μ.integral (localSignedWeakTest X k)| < ε / 3 := by
    have hterm_le := (summable_localSignedWeakDist (μs i) μ).le_tsum k
      fun _ _ ↦ mul_nonneg (by positivity) (le_min zero_le_one (abs_nonneg _))
    have hdist_lt : localSignedWeakDist (μs i) μ < η := by
      simpa [Real.dist_eq, abs_of_nonneg (localSignedWeakDist_nonneg _ _)] using hN i hi
    have hmin_lt : min 1 |(μs i).integral (localSignedWeakTest X k) -
        μ.integral (localSignedWeakTest X k)| < min 1 (ε / 3) :=
      (mul_lt_mul_iff_right₀ (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ k)).mp
        (hterm_le.trans_lt hdist_lt)
    exact lt_of_not_ge fun hge ↦
      hmin_lt.not_ge (le_min (min_le_left _ _) ((min_le_right _ _).trans hge))
  rw [Real.dist_eq]
  have htri : |(μs i).integral f - μ.integral f| ≤
      |(μs i).integral f - (μs i).integral (localSignedWeakTest X k)| +
        (|(μs i).integral (localSignedWeakTest X k) - μ.integral (localSignedWeakTest X k)| +
          |μ.integral f - μ.integral (localSignedWeakTest X k)|) := by
    calc |(μs i).integral f - μ.integral f|
        = |((μs i).integral f - (μs i).integral (localSignedWeakTest X k)) +
            (((μs i).integral (localSignedWeakTest X k) - μ.integral (localSignedWeakTest X k)) -
              (μ.integral f - μ.integral (localSignedWeakTest X k)))| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))
  linarith

end DistCore

section BorelMetrization

variable {X : Type*} [MetricSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

private lemma integral_eq_implies_eq {μ ν : LocalSignedMeasure X}
    (h : ∀ f : C_c(X, ℝ), μ.integral f = ν.integral f) : μ = ν := by
  have _ := (μ.isBoundedlyFinite_posPart.add ν.isBoundedlyFinite_negPart).isLocallyFiniteMeasure
  have _ := (ν.isBoundedlyFinite_posPart.add μ.isBoundedlyFinite_negPart).isLocallyFiniteMeasure
  have _ : (μ.posPart + ν.negPart).Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have _ : (ν.posPart + μ.negPart).Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have _ := μ.isBoundedlyFinite_posPart.isFiniteMeasureOnCompacts
  have _ := μ.isBoundedlyFinite_negPart.isFiniteMeasureOnCompacts
  have _ := ν.isBoundedlyFinite_posPart.isFiniteMeasureOnCompacts
  have _ := ν.isBoundedlyFinite_negPart.isFiniteMeasureOnCompacts
  have hmeas : μ.posPart + ν.negPart = ν.posPart + μ.negPart := by
    refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
    rw [integral_add_measure f.integrable f.integrable,
      integral_add_measure f.integrable f.integrable]
    have hf := h f; simp only [LocalSignedMeasure.integral_def] at hf; linarith
  exact LocalSignedMeasure.eq_iff_posPart_add_eq.mpr hmeas

/-- Uniqueness of local weak* limits on locally compact second-countable metric Borel spaces. -/
theorem TendstoLocalSignedWeak.unique {μs : ℕ → LocalSignedMeasure X} {μ ν : LocalSignedMeasure X}
    (hμ : TendstoLocalSignedWeak μs μ) (hν : TendstoLocalSignedWeak μs ν) : μ = ν :=
  integral_eq_implies_eq fun f ↦ tendsto_nhds_unique (hμ f) (hν f)

/-- Definiteness of `MeasureTheory.localSignedWeakDist`: `d_{w*}(μ, ν) = 0 ↔ μ = ν`. -/
@[simp, grind =] theorem localSignedWeakDist_eq_zero_iff {μ ν : LocalSignedMeasure X} :
    localSignedWeakDist μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h ↦ integral_eq_implies_eq fun f ↦ ?_, fun h ↦ h ▸ localSignedWeakDist_self ν⟩
  have hDk : ∀ k : ℕ, μ.integral (localSignedWeakTest X k) =
      ν.integral (localSignedWeakTest X k) := fun k ↦ by
    have hle := (summable_localSignedWeakDist μ ν).le_tsum k
      fun _ _ ↦ mul_nonneg (by positivity) (le_min zero_le_one (abs_nonneg _))
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ k * min 1
        |μ.integral (localSignedWeakTest X k) - ν.integral (localSignedWeakTest X k)| :=
      mul_nonneg (by positivity) (le_min zero_le_one (abs_nonneg _))
    have hzero : (1 / 2 : ℝ) ^ k * min 1
        |μ.integral (localSignedWeakTest X k) - ν.integral (localSignedWeakTest X k)| = 0 :=
      le_antisymm (hle.trans_eq h) hnn
    rcases mul_eq_zero.mp hzero with hpow | hmin
    · exact absurd hpow (pow_ne_zero _ (by norm_num))
    · rcases min_eq_iff.mp hmin with ⟨h1, _⟩ | ⟨habs, _⟩
      · norm_num at h1
      · exact sub_eq_zero.mp (abs_eq_zero.mp habs)
  obtain ⟨K, hK_comp, hfK, happrox⟩ := localSignedWeakTest_spec f
  refine eq_of_forall_dist_le fun δ hδ ↦ ?_; rw [Real.dist_eq]
  let M : ℝ := μ.totalVariation.real K + ν.totalVariation.real K + 1
  have hM : 0 < M := by positivity
  let ε : ℝ := δ / M; have hε : 0 < ε := div_pos hδ hM
  obtain ⟨k, hkK, hk_unif⟩ := happrox ε hε
  have h1 := abs_integral_sub_weakTest_le μ hK_comp hfK hkK hk_unif
  have h2 := abs_integral_sub_weakTest_le ν hK_comp hfK hkK hk_unif
  calc |μ.integral f - ν.integral f|
      = |(μ.integral f - μ.integral (localSignedWeakTest X k)) -
          (ν.integral f - ν.integral (localSignedWeakTest X k))| := by rw [hDk k]; ring_nf
    _ ≤ |μ.integral f - μ.integral (localSignedWeakTest X k)| +
          |ν.integral f - ν.integral (localSignedWeakTest X k)| := abs_sub _ _
    _ ≤ ε * (μ.totalVariation.real K + ν.totalVariation.real K) := by linarith
    _ ≤ ε * M := mul_le_mul_of_nonneg_left (by linarith) hε.le
    _ = δ := div_mul_cancel₀ δ hM.ne'

end BorelMetrization

end Metrization

/-! ### 3. Local weak* sequential precompactness -/

section Precompactness

variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]

omit [BorelSpace X] in
private lemma isLocallyTightBounded_of_ball_bdd {x₀ : X} {ρs : ℕ → Measure X}
    (hbdd : ∀ R : ℝ, 0 < R → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ i, ρs i (Metric.closedBall x₀ R) ≤ C) :
    IsLocallyTightBounded x₀ (range ρs) := by
  refine ⟨fun r hr ↦ ?_, fun r _ ε _ ↦ ?_⟩
  · obtain ⟨C, hC_top, hC⟩ := hbdd r hr
    exact ⟨C.toNNReal, fun _ hρ ↦ by
      rcases hρ with ⟨i, rfl⟩; exact (hC i).trans_eq (ENNReal.coe_toNNReal hC_top).symm⟩
  · exact ⟨Metric.closedBall x₀ r, isCompact_closedBall x₀ r,
      fun _ hρ ↦ by rcases hρ with ⟨i, rfl⟩; simp⟩

/-- **Local weak* sequential precompactness** on proper metric Borel spaces. -/
theorem exists_subseq_tendstoLocalSignedWeak (x₀ : X) (μs : ℕ → LocalSignedMeasure X)
    (hbdd : ∀ R : ℝ, 0 < R → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ i, (μs i).totalVariation (Metric.closedBall x₀ R) ≤ C) :
    ∃ (μ : LocalSignedMeasure X) (φ : ℕ → ℕ),
      StrictMono φ ∧ TendstoLocalSignedWeak (μs ∘ φ) μ := by
  have hpos_bdd : ∀ R : ℝ, 0 < R → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ i, (μs i).posPart (Metric.closedBall x₀ R) ≤ C := fun R hR ↦
    let ⟨C, hC_top, hC⟩ := hbdd R hR
    ⟨C, hC_top, fun i ↦ ((μs i).posPart_le_totalVariation _).trans (hC i)⟩
  obtain ⟨p, φ₁, hp_bf, hφ₁_mono, hp_lim⟩ :=
    (isLocallyTightBounded_iff_seqPrecompact x₀ fun _ hρ ↦ by
      rcases hρ with ⟨i, rfl⟩; exact (μs i).isBoundedlyFinite_posPart).mp
      (isLocallyTightBounded_of_ball_bdd hpos_bdd) (fun i ↦ (μs i).posPart)
      (fun i ↦ mem_range_self i)
  have hneg_bdd : ∀ R : ℝ, 0 < R → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ i, (μs (φ₁ i)).negPart (Metric.closedBall x₀ R) ≤ C := fun R hR ↦
    let ⟨C, hC_top, hC⟩ := hbdd R hR
    ⟨C, hC_top, fun i ↦ ((μs (φ₁ i)).negPart_le_totalVariation _).trans (hC (φ₁ i))⟩
  obtain ⟨q, φ₂, hq_bf, hφ₂_mono, hq_lim⟩ :=
    (isLocallyTightBounded_iff_seqPrecompact x₀ fun _ hρ ↦ by
      rcases hρ with ⟨i, rfl⟩; exact (μs (φ₁ i)).isBoundedlyFinite_negPart).mp
      (isLocallyTightBounded_of_ball_bdd hneg_bdd) (fun i ↦ (μs (φ₁ i)).negPart)
      (fun i ↦ mem_range_self i)
  let μ : LocalSignedMeasure X := LocalSignedMeasure.ofSub p q hp_bf hq_bf
  refine ⟨μ, φ₁ ∘ φ₂, hφ₁_mono.comp hφ₂_mono, fun f ↦ ?_⟩
  have hp_sub : Tendsto (fun i ↦ ∫ y, f y ∂((μs (φ₁ (φ₂ i))).posPart)) atTop (𝓝 (∫ y, f y ∂p)) :=
    (hp_lim f f.continuous f.toBoundedContinuousFunction.isBounded_range
      f.hasCompactSupport.isBounded).comp hφ₂_mono.tendsto_atTop
  have hq_sub : Tendsto (fun i ↦ ∫ y, f y ∂((μs (φ₁ (φ₂ i))).negPart)) atTop (𝓝 (∫ y, f y ∂q)) :=
    hq_lim f f.continuous f.toBoundedContinuousFunction.isBounded_range
      f.hasCompactSupport.isBounded
  have _ := hp_bf.isFiniteMeasureOnCompacts; have _ := hq_bf.isFiniteMeasureOnCompacts
  have hsub : Tendsto (fun i ↦ (μs (φ₁ (φ₂ i))).integral f) atTop
      (𝓝 ((∫ y, f y ∂p) - ∫ y, f y ∂q)) := by
    simp_rw [LocalSignedMeasure.integral_def]
    exact hp_sub.sub hq_sub
  rwa [← LocalSignedMeasure.integral_ofSub p q hp_bf hq_bf f.integrable f.integrable] at hsub

end Precompactness

end MeasureTheory
