module

public import PaperLib.Analysis.PDE.LogarithmicLaplacian.DirichletEnergy

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Lipschitz Bumps, Lattice Truncations, and Geodesic Curves in $\mathbb{H}(\Omega)$

Building on `PaperLib.Analysis.PDE.LogarithmicLaplacian.DirichletEnergy`, this module proves
that Lipschitz functions vanishing outside a bounded domain $\Omega \subseteq E$ belong to
`PaperLib.PDE.LogDirichletSpace E Ω hΩ` ($\mathbb{H}(\Omega)$), constructs radial tent bumps and
orthogonal test pairs on nonempty open sets, and develops lattice truncations (`posPart`, `negPart`,
`absPart`), geodesic combinations $\sigma_t = \sqrt{t u^2 + (1-t) v^2}$, and nonlocal Caccioppoli
reciprocal test functions `invTestFun`.

## Main declarations

* `PaperLib.PDE.LogDirichletSpace.eLogEnergy_lt_top_of_lipschitz`,
  `PaperLib.PDE.LogDirichletSpace.ofLipschitz`, `PaperLib.PDE.LogDirichletSpace.radialTentFun`,
  `PaperLib.PDE.LogDirichletSpace.ballTent`,
  `PaperLib.PDE.LogDirichletSpace.exists_disjoint_ballTent_pair`.
* `PaperLib.PDE.LogDirichletSpace.compLipschitz`, `PaperLib.PDE.LogDirichletSpace.posPart`,
  `PaperLib.PDE.LogDirichletSpace.negPart`, `PaperLib.PDE.LogDirichletSpace.absPart`,
  `PaperLib.PDE.LogDirichletSpace.geodesicComb`, `PaperLib.PDE.LogDirichletSpace.invTestFun`.
-/

public section

noncomputable section

namespace PaperLib.PDE

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal Pointwise Real

namespace LogDirichletSpace

/-! ### 1. Dyadic Integrability of $\|z\|^2 k(z)$ and Radial Tent Functions -/

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma ball_eq_smul_unit {s : ℝ} (hs : 0 < s) :
    ball (0 : E) s = s • ball (0 : E) 1 := by
  ext x
  rw [mem_smul_set_iff_inv_smul_mem₀ hs.ne', mem_ball_zero_iff, mem_ball_zero_iff,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), inv_mul_lt_iff₀ hs, mul_one]

private lemma lintegral_norm_sq_mul_logNearKernel_lt_top :
    ∫⁻ z : E, ENNReal.ofReal (‖z‖ ^ 2 * logNearKernel E z) < ⊤ := by
  let f : E → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (‖z‖ ^ 2 * logNearKernel E z)
  have hout : ∫⁻ z : E, f z = ∫⁻ z in ball (0 : E) 1 \ {0}, f z := by
    rw [← lintegral_indicator (isOpen_ball.measurableSet.diff (measurableSet_singleton 0))]
    congr 1; ext z
    by_cases hz0 : z = 0
    · subst hz0; simp [f]
    · by_cases hz1 : ‖z‖ < 1
      · have hmem : z ∈ ball (0 : E) 1 \ {0} := ⟨mem_ball_zero_iff.mpr hz1, hz0⟩
        simp [hmem]
      · have hnot : z ∉ ball (0 : E) 1 \ {0} := fun h ↦ hz1 (mem_ball_zero_iff.mp h.1)
        simp [hnot, f, logNearKernel_def, hz1]
  rw [hout]
  let S : ℕ → Set E := fun m ↦
    ball (0 : E) ((1 / 2 : ℝ) ^ m) \ ball (0 : E) ((1 / 2 : ℝ) ^ (m + 1))
  have hcover : ball (0 : E) 1 \ {0} ⊆ ⋃ m : ℕ, S m := by
    intro z ⟨hz1, hz0⟩
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have htend : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hex : ∃ m : ℕ, (1 / 2 : ℝ) ^ (m + 1) ≤ ‖z‖ := by
      obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds hz_pos)).exists
      exact ⟨m, (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ m)).trans hm.le⟩
    classical
    let m₀ := Nat.find hex
    have hm₀ : (1 / 2 : ℝ) ^ (m₀ + 1) ≤ ‖z‖ := Nat.find_spec hex
    have hlt : ‖z‖ < (1 / 2 : ℝ) ^ m₀ := by
      rcases eq_or_ne m₀ 0 with hm0 | hm0
      · simpa [hm0] using mem_ball_zero_iff.mp hz1
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        have hnot := Nat.find_min hex (hk ▸ Nat.lt_succ_self k)
        push Not at hnot; simpa [hk] using hnot
    exact mem_iUnion.mpr ⟨m₀, mem_ball_zero_iff.mpr hlt,
      fun hmem ↦ hm₀.not_gt (mem_ball_zero_iff.mp hmem)⟩
  calc ∫⁻ z in ball (0 : E) 1 \ {0}, f z
      ≤ ∑' m : ℕ, ∫⁻ z in S m, f z :=
        (lintegral_mono_set hcover).trans (lintegral_iUnion_le S f)
    _ ≤ ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ Module.finrank ℝ E) *
          volume (ball (0 : E) 1) * (ENNReal.ofReal (1 / 4)) ^ m := by
        refine tsum_le_tsum fun m ↦ ?_
        have hrm : 0 < (1 / 2 : ℝ) ^ m := by positivity
        calc ∫⁻ z in S m, f z
            ≤ ∫⁻ _ in S m, ENNReal.ofReal (((1 / 2 : ℝ) ^ m) ^ 2 *
                (((1 / 2 : ℝ) ^ (m + 1)) ^ Module.finrank ℝ E)⁻¹) := by
              refine setLIntegral_mono measurable_const fun z hz ↦ ENNReal.ofReal_le_ofReal ?_
              have hup : ‖z‖ < (1 / 2 : ℝ) ^ m := mem_ball_zero_iff.mp hz.1
              have hlow : (1 / 2 : ℝ) ^ (m + 1) ≤ ‖z‖ :=
                not_lt.mp (mem_ball_zero_iff.not.mp hz.2)
              have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hlow
              have hdim : 0 < Module.finrank ℝ E :=
                have : Nontrivial E := ⟨⟨z, 0, norm_pos_iff.mp hz_pos⟩⟩
                Module.finrank_pos
              have hz1 : ‖z‖ < 1 := hup.trans_le (pow_le_one₀ (by norm_num) (by norm_num))
              rw [logNearKernel_def]
              simp only [hdim, hz_pos, hz1, and_self, ↓reduceIte]
              exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) hup.le 2)
                (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hlow _))
                (by positivity) (by positivity)
          _ ≤ ENNReal.ofReal (((1 / 2 : ℝ) ^ m) ^ 2 *
                (((1 / 2 : ℝ) ^ (m + 1)) ^ Module.finrank ℝ E)⁻¹) *
                volume (ball (0 : E) ((1 / 2 : ℝ) ^ m)) := by
              rw [setLIntegral_const]; gcongr; exact sdiff_subset
          _ = ENNReal.ofReal ((2 : ℝ) ^ Module.finrank ℝ E) *
                volume (ball (0 : E) 1) * (ENNReal.ofReal (1 / 4)) ^ m := by
              rw [ball_eq_smul_unit hrm, Measure.addHaar_smul,
                abs_of_pos (by positivity : (0 : ℝ) < ((1 / 2 : ℝ) ^ m) ^ Module.finrank ℝ E),
                ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
              set a : ℝ := (1 / 2 : ℝ) ^ (m + 1) with ha
              have ha_pos : 0 < a := by rw [ha]; positivity
              have hrad : (a ^ Module.finrank ℝ E)⁻¹ *
                  ((1 / 2 : ℝ) ^ m) ^ Module.finrank ℝ E = (2 : ℝ) ^ Module.finrank ℝ E := by
                have h1 : (1 / 2 : ℝ) ^ m = 2 * a := by rw [ha, pow_succ]; ring
                rw [h1, mul_pow, mul_comm ((2 : ℝ) ^ _), ← mul_assoc,
                  inv_mul_cancel₀ (pow_ne_zero _ ha_pos.ne'), one_mul]
              have halg : ((1 / 2 : ℝ) ^ m) ^ 2 * (a ^ Module.finrank ℝ E)⁻¹ *
                  ((1 / 2 : ℝ) ^ m) ^ Module.finrank ℝ E =
                  (2 : ℝ) ^ Module.finrank ℝ E * ((1 / 4 : ℝ) ^ m) := by
                calc ((1 / 2 : ℝ) ^ m) ^ 2 * (a ^ Module.finrank ℝ E)⁻¹ *
                      ((1 / 2 : ℝ) ^ m) ^ Module.finrank ℝ E
                    = ((1 / 2 : ℝ) ^ m) ^ 2 *
                        ((a ^ Module.finrank ℝ E)⁻¹ * ((1 / 2 : ℝ) ^ m) ^ Module.finrank ℝ E) := by
                      ring
                  _ = ((1 / 2 : ℝ) ^ m) ^ 2 * (2 : ℝ) ^ Module.finrank ℝ E := by rw [hrad]
                  _ = (2 : ℝ) ^ Module.finrank ℝ E * ((1 / 4 : ℝ) ^ m) := by
                      rw [← pow_mul, mul_comm m 2, pow_mul]; norm_num; ring
              rw [halg, ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by norm_num),
                mul_right_comm]
    _ < ⊤ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
        refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top) ?_
        rw [ENNReal.inv_lt_top]
        refine tsub_pos_iff_lt.mpr ?_
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by norm_num)

end Helpers

section RadialTentPure

variable {E : Type*} [NormedAddCommGroup E]

/-- Pointwise radial tent function equal to `1` on `ball x₀ r`, decreasing linearly to `0` outside
`ball x₀ (2 * r)`, bounded in `[0, 1]`, and taking value `0` when `r ≤ 0`. -/
def radialTentFun (x₀ : E) (r : ℝ) (x : E) : ℝ :=
  if 0 < r then min 1 (max 0 (2 - ‖x - x₀‖ / r)) else 0

theorem radialTentFun_def (x₀ : E) (r : ℝ) (x : E) :
    radialTentFun x₀ r x = if 0 < r then min 1 (max 0 (2 - ‖x - x₀‖ / r)) else 0 := by
  rw [radialTentFun]

theorem lipschitzWith_radialTentFun (x₀ : E) {r : ℝ} (hr : 0 < r) :
    LipschitzWith ⟨r⁻¹, inv_nonneg.mpr hr.le⟩ (radialTentFun x₀ r) := by
  have h3 : LipschitzWith ⟨r⁻¹, inv_nonneg.mpr hr.le⟩ (fun x : E ↦ 2 - ‖x - x₀‖ / r) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq]
    have hnorm : |‖x - x₀‖ - ‖y - x₀‖| ≤ dist x y := by
      have h := abs_norm_sub_norm_le (x - x₀) (y - x₀)
      rwa [show (x - x₀) - (y - x₀) = x - y by abel, ← dist_eq_norm x y] at h
    calc |(2 - ‖x - x₀‖ / r) - (2 - ‖y - x₀‖ / r)|
        = r⁻¹ * |‖x - x₀‖ - ‖y - x₀‖| := by
          rw [show (2 - ‖x - x₀‖ / r) - (2 - ‖y - x₀‖ / r) =
            -(r⁻¹ * (‖x - x₀‖ - ‖y - x₀‖)) by field_simp [hr.ne']; ring,
            abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hr)]
      _ ≤ (⟨r⁻¹, inv_nonneg.mpr hr.le⟩ : ℝ≥0) * dist x y :=
          mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hr.le)
  have hm : max (0 : ℝ≥0) ⟨r⁻¹, inv_nonneg.mpr hr.le⟩ = ⟨r⁻¹, inv_nonneg.mpr hr.le⟩ :=
    max_eq_right zero_le
  have h4 := (LipschitzWith.const 1).min ((LipschitzWith.const 0).max h3)
  rw [hm, hm] at h4
  have heq : radialTentFun x₀ r = fun x ↦ min 1 (max 0 (2 - ‖x - x₀‖ / r)) :=
    funext fun x ↦ by rw [radialTentFun_def, ite_eq_left hr]
  rwa [heq]

theorem radialTentFun_nonneg (x₀ : E) (r : ℝ) (x : E) : 0 ≤ radialTentFun x₀ r x := by
  rw [radialTentFun_def]
  split_ifs
  · exact le_min zero_le_one (le_max_left 0 _)
  · exact le_rfl

theorem radialTentFun_le_one (x₀ : E) (r : ℝ) (x : E) : radialTentFun x₀ r x ≤ 1 := by
  rw [radialTentFun_def]
  split_ifs
  · exact min_le_left 1 _
  · exact zero_le_one

theorem radialTentFun_eq_one {x₀ x : E} {r : ℝ} (hr : 0 < r) (hx : x ∈ ball x₀ r) :
    radialTentFun x₀ r x = 1 := by
  rw [mem_ball, dist_eq_norm] at hx
  have hdiv : ‖x - x₀‖ / r < 1 := (div_lt_one hr).mpr hx
  rw [radialTentFun_def, ite_eq_left hr, max_eq_right (by linarith), min_eq_left (by linarith)]

theorem radialTentFun_eq_zero {x₀ x : E} {r : ℝ} (hr : 0 < r) (hx : x ∉ ball x₀ (2 * r)) :
    radialTentFun x₀ r x = 0 := by
  rw [mem_ball, dist_eq_norm, not_lt] at hx
  have hdiv : 2 ≤ ‖x - x₀‖ / r := (le_div_iff₀ hr).mpr (by linarith)
  rw [radialTentFun_def, ite_eq_left hr, max_eq_left (by linarith), min_eq_right zero_le_one]

end RadialTentPure

/-! ### 2. Lipschitz Functions and Radial Tent Bumps in $\mathbb{H}(\Omega)$ -/

section LipschitzBumps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set E} {hΩ : Bornology.IsBounded Ω}

/-- Any Lipschitz function $f : E \to \mathbb{R}$ vanishing outside a bounded set $\Omega$ has
finite near-field logarithmic energy `eLogEnergy E f < ⊤`. -/
theorem eLogEnergy_lt_top_of_lipschitz (hΩ : Bornology.IsBounded Ω) {K : ℝ≥0} {f : E → ℝ}
    (hf_lip : LipschitzWith K f) (hf_out : ∀ x, x ∉ Ω → f x = 0) :
    eLogEnergy E f < ⊤ := by
  obtain ⟨R, hR⟩ := hΩ.subset_ball (0 : E)
  let R₁ : ℝ := max R 0 + 1
  have hR₁ : Ω ⊆ ball (0 : E) (max R 0) :=
    hR.trans (ball_subset_ball (le_max_left R 0))
  rw [eLogEnergy_eq_lintegral_shift hf_lip.continuous.measurable.aemeasurable]
  calc ∫⁻ z : E, ENNReal.ofReal (logNearKernel E z) *
        ∫⁻ x : E, ENNReal.ofReal ((f x - f (x - z)) ^ 2)
      ≤ ∫⁻ z : E, ENNReal.ofReal (logNearKernel E z) *
          (ENNReal.ofReal ((K : ℝ) ^ 2 * ‖z‖ ^ 2) * volume (ball (0 : E) R₁)) := by
        refine lintegral_mono fun z ↦ ?_
        by_cases hz1 : ‖z‖ < 1
        · gcongr
          have hsupp : ∀ x : E, x ∉ ball (0 : E) R₁ → (f x - f (x - z)) ^ 2 = 0 := by
            intro x hx
            have hx_not : x ∉ Ω :=
              fun hm ↦ hx (ball_subset_ball (by dsimp [R₁]; linarith) (hR₁ hm))
            have hxz_not : x - z ∉ Ω := by
              intro hm
              have hxz : ‖x - z‖ < max R 0 := mem_ball_zero_iff.mp (hR₁ hm)
              have hxr : ‖x‖ < R₁ := by
                calc ‖x‖ = ‖(x - z) + z‖ := by abel_nf
                  _ ≤ ‖x - z‖ + ‖z‖ := norm_add_le _ _
                  _ < max R 0 + 1 := by linarith
              exact hx (mem_ball_zero_iff.mpr hxr)
            simp [hf_out x hx_not, hf_out (x - z) hxz_not]
          calc ∫⁻ x : E, ENNReal.ofReal ((f x - f (x - z)) ^ 2)
              = ∫⁻ x in ball (0 : E) R₁, ENNReal.ofReal ((f x - f (x - z)) ^ 2) := by
                rw [← lintegral_indicator isOpen_ball.measurableSet]
                congr 1; ext x
                by_cases hx : x ∈ ball (0 : E) R₁ <;> simp [hx, hsupp x]
            _ ≤ ∫⁻ _ in ball (0 : E) R₁, ENNReal.ofReal ((K : ℝ) ^ 2 * ‖z‖ ^ 2) := by
                refine setLIntegral_mono measurable_const fun x _ ↦ ENNReal.ofReal_le_ofReal ?_
                have hdist := hf_lip.dist_le_mul x (x - z)
                rw [Real.dist_eq, dist_eq_norm, sub_sub_cancel] at hdist
                have hsq := pow_le_pow_left₀ (abs_nonneg _) hdist 2
                simpa [sq_abs, mul_pow] using hsq
            _ = ENNReal.ofReal ((K : ℝ) ^ 2 * ‖z‖ ^ 2) * volume (ball (0 : E) R₁) :=
                setLIntegral_const _ _
        · rw [logNearKernel_def]; simp [hz1]
    _ = ENNReal.ofReal ((K : ℝ) ^ 2) * volume (ball (0 : E) R₁) *
          ∫⁻ z : E, ENNReal.ofReal (‖z‖ ^ 2 * logNearKernel E z) := by
        rw [← lintegral_const_mul' _ _
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)]
        refine lintegral_congr fun z ↦ ?_
        rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_mul (sq_nonneg ‖z‖)]
        ring
    _ < ⊤ := ENNReal.mul_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_ne_top.lt_top measure_ball_lt_top)
        lintegral_norm_sq_mul_logNearKernel_lt_top

private lemma memLp_of_lipschitz_outside_zero (hΩ : Bornology.IsBounded Ω) {K : ℝ≥0} {f : E → ℝ}
    (hf_lip : LipschitzWith K f) (hf_out : ∀ x, x ∉ Ω → f x = 0) :
    MemLp f 2 (volume : Measure E) := by
  obtain ⟨R, hR⟩ := hΩ.subset_closedBall (0 : E)
  let B : Set E := closedBall (0 : E) R
  obtain ⟨M, hM⟩ := isCompact_closedBall (0 : E) R |>.exists_bound_of_continuousOn
    hf_lip.continuous.continuousOn
  have hdom : MemLp (B.indicator fun _ : E ↦ max M 0) 2 volume :=
    memLp_indicator_const 2 isClosed_closedBall.measurableSet.nullMeasurableSet (max M 0)
      (Or.inr measure_closedBall_lt_top.ne)
  refine hdom.mono' hf_lip.continuous.measurable.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ B
  · rw [indicator_of_mem hx]; exact (hM x hx).trans (le_max_left M 0)
  · rw [indicator_of_notMem hx, hf_out x fun hm ↦ hx (hR hm), norm_zero]

/-- Construct an element of `LogDirichletSpace E Ω hΩ` from a Lipschitz function `f : E → ℝ`
vanishing outside `Ω`. -/
def ofLipschitz (hΩ : Bornology.IsBounded Ω) {K : ℝ≥0} (f : E → ℝ)
    (hf_lip : LipschitzWith K f) (hf_out : ∀ x, x ∉ Ω → f x = 0) :
    LogDirichletSpace E Ω hΩ :=
  let hmem := memLp_of_lipschitz_outside_zero hΩ hf_lip hf_out
  { toLp := hmem.toLp f
    ae_zero_outside := by
      filter_upwards [hmem.coeFn_toLp] with x hx hnot
      rw [hx, hf_out x hnot]
    eLogEnergy_lt_top := by
      rw [eLogEnergy_congr_ae hmem.coeFn_toLp]
      exact eLogEnergy_lt_top_of_lipschitz hΩ hf_lip hf_out }

theorem coeFn_ofLipschitz (hΩ : Bornology.IsBounded Ω) {K : ℝ≥0} (f : E → ℝ)
    (hf_lip : LipschitzWith K f) (hf_out : ∀ x, x ∉ Ω → f x = 0) :
    (ofLipschitz hΩ f hf_lip hf_out : E → ℝ) =ᵐ[volume] f := by
  rw [ofLipschitz]
  exact (memLp_of_lipschitz_outside_zero hΩ hf_lip hf_out).coeFn_toLp

/-- Radial tent element of `LogDirichletSpace E Ω hΩ` supported in `ball x₀ (2 * r) ⊆ Ω` and equal
to `1` a.e. on `ball x₀ r`. -/
def ballTent (hΩ : Bornology.IsBounded Ω) (x₀ : E) {r : ℝ} (hr : 0 < r)
    (hsub : ball x₀ (2 * r) ⊆ Ω) : LogDirichletSpace E Ω hΩ :=
  ofLipschitz hΩ (radialTentFun x₀ r) (lipschitzWith_radialTentFun x₀ hr)
    fun _ hx ↦ radialTentFun_eq_zero hr fun hm ↦ hx (hsub hm)

theorem coeFn_ballTent (hΩ : Bornology.IsBounded Ω) (x₀ : E) {r : ℝ} (hr : 0 < r)
    (hsub : ball x₀ (2 * r) ⊆ Ω) :
    (ballTent hΩ x₀ hr hsub : E → ℝ) =ᵐ[volume] radialTentFun x₀ r :=
  coeFn_ofLipschitz hΩ _ _ _

theorem ballTent_ne_zero (hΩ : Bornology.IsBounded Ω) (x₀ : E) {r : ℝ} (hr : 0 < r)
    (hsub : ball x₀ (2 * r) ⊆ Ω) :
    ballTent hΩ x₀ hr hsub ≠ 0 := by
  intro h0
  have hae : radialTentFun x₀ r =ᵐ[volume] (0 : E → ℝ) :=
    (coeFn_ballTent hΩ x₀ hr hsub).symm.trans
      (h0 ▸ Lp.coeFn_zero ℝ 2 (volume : Measure E))
  have hball_pos : 0 < volume (ball x₀ r) := measure_ball_pos volume x₀ hr
  have hsub0 : ball x₀ r ⊆ {x : E | radialTentFun x₀ r x ≠ 0} := by
    intro x hx; simp [radialTentFun_eq_one hr hx]
  exact hball_pos.ne' (measure_mono_null hsub0 hae)

/-- On any nonempty bounded open subset `Ω ⊆ E` (`[Nontrivial E]`), there exist two nonzero
nonnegative radial tent functions in `LogDirichletSpace E Ω hΩ` with disjoint open supports, hence
linearly independent over `ℝ`. -/
theorem exists_disjoint_ballTent_pair [Nontrivial E] (hΩ : Bornology.IsBounded Ω)
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) :
    ∃ u₁ u₂ : LogDirichletSpace E Ω hΩ,
      u₁ ≠ 0 ∧ u₂ ≠ 0 ∧ (∀ᵐ x ∂(volume : Measure E), 0 ≤ u₁ x ∧ 0 ≤ u₂ x) ∧
      ⟪u₁.toLp, u₂.toLp⟫_ℝ = 0 ∧ LinearIndependent ℝ ![u₁, u₂] := by
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hΩ_open x₀ hx₀
  obtain ⟨e₀, he₀⟩ := exists_norm_eq E (c := R / 2) (by positivity)
  let x₁ : E := x₀ + e₀
  have hr : 0 < R / 8 := by positivity
  have hsub₀ : ball x₀ (2 * (R / 8)) ⊆ Ω :=
    (ball_subset_ball (by linarith)).trans hR_sub
  have hsub₁ : ball x₁ (2 * (R / 8)) ⊆ Ω := by
    refine Subset.trans (fun y hy ↦ ?_) hR_sub
    rw [mem_ball, dist_eq_norm] at hy ⊢
    calc ‖y - x₀‖ = ‖(y - x₁) + e₀‖ := by simp [x₁]; abel_nf
      _ ≤ ‖y - x₁‖ + ‖e₀‖ := norm_add_le _ _
      _ < 2 * (R / 8) + R / 2 := by linarith
      _ < R := by linarith
  have hdisj : Disjoint (ball x₀ (2 * (R / 8))) (ball x₁ (2 * (R / 8))) := by
    rw [disjoint_left]
    intro y hy₀ hy₁
    rw [mem_ball, dist_eq_norm] at hy₀ hy₁
    have : ‖e₀‖ ≤ ‖y - x₀‖ + ‖y - x₁‖ := by
      calc ‖e₀‖ = ‖(y - x₀) - (y - x₁)‖ := by simp [x₁]
        _ ≤ ‖y - x₀‖ + ‖y - x₁‖ := norm_sub_le _ _
    linarith
  let u₁ := ballTent hΩ x₀ hr hsub₀
  let u₂ := ballTent hΩ x₁ hr hsub₁
  have hu₁_ne : u₁ ≠ 0 := ballTent_ne_zero hΩ x₀ hr hsub₀
  have hu₂_ne : u₂ ≠ 0 := ballTent_ne_zero hΩ x₁ hr hsub₁
  have horth : ⟪u₁.toLp, u₂.toLp⟫_ℝ = 0 := by
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [coeFn_ballTent hΩ x₀ hr hsub₀, coeFn_ballTent hΩ x₁ hr hsub₁]
      with x hx₁ hx₂
    simp only [Pi.zero_apply, RCLike.inner_apply, conj_trivial]
    rw [← coe_apply, ← coe_apply, hx₁, hx₂]
    by_cases h0 : x ∈ ball x₀ (2 * (R / 8))
    · rw [radialTentFun_eq_zero hr (disjoint_left.mp hdisj h0), zero_mul]
    · rw [radialTentFun_eq_zero hr h0, mul_zero]
  refine ⟨u₁, u₂, hu₁_ne, hu₂_ne, ?_, horth, ?_⟩
  · filter_upwards [coeFn_ballTent hΩ x₀ hr hsub₀, coeFn_ballTent hΩ x₁ hr hsub₁]
      with x hx₁ hx₂
    rw [hx₁, hx₂]
    exact ⟨radialTentFun_nonneg _ _ _, radialTentFun_nonneg _ _ _⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hgLp : g 0 • u₁.toLp + g 1 • u₂.toLp = 0 := by
      have h := congrArg toLp hg
      simpa [Fin.sum_univ_two] using h
    have horth' : ⟪u₂.toLp, u₁.toLp⟫_ℝ = 0 := by rw [real_inner_comm, horth]
    fin_cases i
    · have h0 := congrArg (fun w ↦ ⟪w, u₁.toLp⟫_ℝ) hgLp
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, horth', mul_zero,
        add_zero, inner_zero_left, real_inner_self_eq_norm_sq] at h0
      have hn : ‖u₁.toLp‖ ^ 2 ≠ 0 :=
        pow_ne_zero 2 (norm_ne_zero_iff.mpr fun h ↦ hu₁_ne (toLp_injective h))
      exact (mul_eq_zero.mp h0).resolve_right hn
    · have h1 := congrArg (fun w ↦ ⟪w, u₂.toLp⟫_ℝ) hgLp
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, horth, mul_zero, zero_add,
        inner_zero_left, real_inner_self_eq_norm_sq] at h1
      have hn : ‖u₂.toLp‖ ^ 2 ≠ 0 :=
        pow_ne_zero 2 (norm_ne_zero_iff.mpr fun h ↦ hu₂_ne (toLp_injective h))
      exact (mul_eq_zero.mp h1).resolve_right hn

end LipschitzBumps

/-! ### 3. Lattice Truncations and Geodesic Combinations -/

section PureLipschitzSq

private lemma lipschitzWith_sq_of_bounded {E : Type*} [PseudoMetricSpace E] {K B : ℝ≥0}
    {η : E → ℝ} (hη_lip : LipschitzWith K η) (hη_bdd : ∀ x, |η x| ≤ B) :
    LipschitzWith (2 * B * K) (fun x ↦ (η x) ^ 2) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq]
  have hsum : |η x + η y| ≤ 2 * (B : ℝ) := by
    calc |η x + η y| ≤ |η x| + |η y| := abs_add_le _ _
      _ ≤ B + B := add_le_add (hη_bdd x) (hη_bdd y)
      _ = 2 * (B : ℝ) := by ring
  have hd := hη_lip.dist_le_mul x y
  rw [Real.dist_eq] at hd
  calc |(η x) ^ 2 - (η y) ^ 2|
      = |η x + η y| * |η x - η y| := by rw [← abs_mul]; ring_nf
    _ ≤ (2 * (B : ℝ)) * ((K : ℝ) * dist x y) :=
        mul_le_mul hsum hd (abs_nonneg _) (by positivity)
    _ = ((2 * B * K : ℝ≥0) : ℝ) * dist x y := by push_cast; ring

end PureLipschitzSq

section Truncations

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set E} {hΩ : Bornology.IsBounded Ω}

private lemma memLp_compLipschitz {K : ℝ≥0} (Φ : ℝ → ℝ) (hΦ_lip : LipschitzWith K Φ)
    (hΦ0 : Φ 0 = 0) (u : LogDirichletSpace E Ω hΩ) :
    MemLp (fun x ↦ Φ (u x)) 2 (volume : Measure E) := by
  have hmeas : AEStronglyMeasurable (fun x ↦ Φ (u x)) volume :=
    hΦ_lip.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u.toLp)
  have hdom : MemLp (fun x ↦ (K : ℝ) * ‖(u.toLp : E → ℝ) x‖) 2 (volume : Measure E) :=
    (Lp.memLp u.toLp).norm.const_mul (K : ℝ)
  refine hdom.mono' hmeas (.of_forall fun x ↦ ?_)
  have hd := hΦ_lip.dist_le_mul (u x) 0
  simpa [Real.dist_eq, hΦ0, coe_apply] using hd

/-- Lifting a Lipschitz real map $\Phi : \mathbb{R} \to \mathbb{R}$ with $\Phi(0) = 0$ to
`LogDirichletSpace E Ω hΩ`. -/
def compLipschitz {K : ℝ≥0} (Φ : ℝ → ℝ) (hΦ_lip : LipschitzWith K Φ) (hΦ0 : Φ 0 = 0)
    (u : LogDirichletSpace E Ω hΩ) : LogDirichletSpace E Ω hΩ :=
  let hmem := memLp_compLipschitz Φ hΦ_lip hΦ0 u
  { toLp := hmem.toLp (fun x ↦ Φ (u x))
    ae_zero_outside := by
      filter_upwards [hmem.coeFn_toLp, u.ae_zero_outside] with x hx hu hnot
      rw [hx, hu hnot, hΦ0]
    eLogEnergy_lt_top := by
      rw [eLogEnergy_congr_ae hmem.coeFn_toLp]
      calc eLogEnergy E (fun x ↦ Φ (u x))
          ≤ ENNReal.ofReal ((K : ℝ) ^ 2) * eLogEnergy E u := by
            rw [eLogEnergy_def, eLogEnergy_def,
              ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine lintegral_mono fun p ↦ ?_
            rw [← ENNReal.ofReal_mul (sq_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hd := hΦ_lip.dist_le_mul (u p.1) (u p.2)
            rw [Real.dist_eq, Real.dist_eq] at hd
            have hsq := pow_le_pow_left₀ (abs_nonneg _) hd 2
            rw [sq_abs, mul_pow, sq_abs] at hsq
            exact (mul_le_mul_of_nonneg_right hsq (logNearKernel_nonneg _)).trans_eq (by ring)
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top u.eLogEnergy_lt_top }

theorem coeFn_compLipschitz {K : ℝ≥0} (Φ : ℝ → ℝ) (hΦ_lip : LipschitzWith K Φ) (hΦ0 : Φ 0 = 0)
    (u : LogDirichletSpace E Ω hΩ) :
    (compLipschitz Φ hΦ_lip hΦ0 u : E → ℝ) =ᵐ[volume] fun x ↦ Φ (u x) := by
  rw [compLipschitz]
  exact (memLp_compLipschitz Φ hΦ_lip hΦ0 u).coeFn_toLp

/-- Positive part $u^+(x) = \max(u(x), 0)$ on `LogDirichletSpace E Ω hΩ`. -/
def posPart (u : LogDirichletSpace E Ω hΩ) : LogDirichletSpace E Ω hΩ :=
  compLipschitz (fun s ↦ max s 0) (LipschitzWith.id.max (LipschitzWith.const 0)) (max_self 0) u

/-- Negative part $u^-(x) = \max(-u(x), 0)$ on `LogDirichletSpace E Ω hΩ`. -/
def negPart (u : LogDirichletSpace E Ω hΩ) : LogDirichletSpace E Ω hΩ :=
  posPart (-u)

/-- Pointwise absolute value $|u|(x) = |u(x)|$ on `LogDirichletSpace E Ω hΩ`. -/
def absPart (u : LogDirichletSpace E Ω hΩ) : LogDirichletSpace E Ω hΩ :=
  posPart u + negPart u

theorem coeFn_posPart (u : LogDirichletSpace E Ω hΩ) :
    (posPart u : E → ℝ) =ᵐ[volume] fun x ↦ max (u x) 0 :=
  coeFn_compLipschitz _ _ _ u

theorem coeFn_negPart (u : LogDirichletSpace E Ω hΩ) :
    (negPart u : E → ℝ) =ᵐ[volume] fun x ↦ max (-u x) 0 := by
  filter_upwards [coeFn_posPart (-u), Lp.coeFn_neg u.toLp] with x hx hneg
  rw [negPart, hx, coe_apply, toLp_neg, hneg, Pi.neg_apply, coe_apply]

theorem posPart_neg (u : LogDirichletSpace E Ω hΩ) : posPart (-u) = negPart u := by
  rw [negPart]

theorem negPart_neg (u : LogDirichletSpace E Ω hΩ) : negPart (-u) = posPart u := by
  rw [negPart, neg_neg]

theorem posPart_sub_negPart (u : LogDirichletSpace E Ω hΩ) :
    posPart u - negPart u = u := by
  apply toLp_injective
  rw [toLp_sub, Lp.ext_iff]
  filter_upwards [Lp.coeFn_sub (posPart u).toLp (negPart u).toLp,
    coeFn_posPart u, coeFn_negPart u] with x hsub hp hn
  rw [hsub, Pi.sub_apply, ← coe_apply, ← coe_apply, hp, hn, ← coe_apply]
  rcases le_total 0 (u x) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
  · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]

theorem coeFn_absPart (u : LogDirichletSpace E Ω hΩ) :
    (absPart u : E → ℝ) =ᵐ[volume] fun x ↦ |u x| := by
  filter_upwards [Lp.coeFn_add (posPart u).toLp (negPart u).toLp,
    coeFn_posPart u, coeFn_negPart u] with x hadd hp hn
  rw [absPart, coe_apply, toLp_add, hadd, Pi.add_apply, ← coe_apply, ← coe_apply, hp, hn]
  rcases le_total 0 (u x) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h, add_zero]
  · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h, zero_add]

theorem inner_posPart_negPart (u : LogDirichletSpace E Ω hΩ) :
    ⟪(posPart u).toLp, (negPart u).toLp⟫_ℝ = 0 := by
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [coeFn_posPart u, coeFn_negPart u] with x hp hn
  simp only [Pi.zero_apply, RCLike.inner_apply, conj_trivial]
  rw [← coe_apply, ← coe_apply, hp, hn]
  rcases le_total 0 (u x) with h | h
  · rw [max_eq_right (by linarith : -u x ≤ 0), zero_mul]
  · rw [max_eq_right h, mul_zero]

theorem norm_toLp_sq_eq_posPart_add_negPart (u : LogDirichletSpace E Ω hΩ) :
    ‖u.toLp‖ ^ 2 = ‖(posPart u).toLp‖ ^ 2 + ‖(negPart u).toLp‖ ^ 2 := by
  have heq : u.toLp = (posPart u).toLp - (negPart u).toLp := by
    rw [← toLp_sub, posPart_sub_negPart]
  have horth2 : ⟪(negPart u).toLp, (posPart u).toLp⟫_ℝ = 0 := by
    rw [real_inner_comm, inner_posPart_negPart]
  rw [heq, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_posPart_negPart, horth2, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

@[simp]
theorem norm_absPart_toLp (u : LogDirichletSpace E Ω hΩ) :
    ‖(absPart u).toLp‖ = ‖u.toLp‖ := by
  have hsq : ‖(absPart u).toLp‖ ^ 2 = ‖u.toLp‖ ^ 2 := by
    have heq : (absPart u).toLp = (posPart u).toLp + (negPart u).toLp := by
      rw [absPart, toLp_add]
    have horth2 : ⟪(negPart u).toLp, (posPart u).toLp⟫_ℝ = 0 := by
      rw [real_inner_comm, inner_posPart_negPart]
    rw [heq, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
      inner_add_right, inner_posPart_negPart, horth2, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, norm_toLp_sq_eq_posPart_add_negPart u]
    ring
  nlinarith [norm_nonneg (absPart u).toLp, norm_nonneg u.toLp]

theorem posPart_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (u : LogDirichletSpace E Ω hΩ) :
    posPart (c • u) = c • posPart u := by
  apply toLp_injective
  rw [toLp_smul, Lp.ext_iff]
  filter_upwards [coeFn_posPart (c • u), Lp.coeFn_smul c (posPart u).toLp,
    Lp.coeFn_smul c u.toLp, coeFn_posPart u] with x hp_cu hsm_p hsm_u hp_u
  rw [← coe_apply, hp_cu, hsm_p, Pi.smul_apply, smul_eq_mul, ← coe_apply, hp_u,
    coe_apply, toLp_smul, hsm_u, Pi.smul_apply, smul_eq_mul, ← coe_apply,
    mul_max_of_nonneg _ _ hc, mul_zero]

theorem negPart_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (u : LogDirichletSpace E Ω hΩ) :
    negPart (c • u) = c • negPart u := by
  rw [negPart, ← smul_neg, posPart_smul_of_nonneg hc (-u), negPart]

theorem ell2_comb_sq_sub_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (a₁ a₂ b₁ b₂ : ℝ) :
    t * a₁ * a₂ + (1 - t) * b₁ * b₂ ≤
      Real.sqrt (t * a₁ ^ 2 + (1 - t) * b₁ ^ 2) *
        Real.sqrt (t * a₂ ^ 2 + (1 - t) * b₂ ^ 2) := by
  have ht1' : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  by_cases hneg : t * a₁ * a₂ + (1 - t) * b₁ * b₂ ≤ 0
  · exact hneg.trans (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · push Not at hneg
    have hcs : (t * a₁ * a₂ + (1 - t) * b₁ * b₂) ^ 2 ≤
        (t * a₁ ^ 2 + (1 - t) * b₁ ^ 2) * (t * a₂ ^ 2 + (1 - t) * b₂ ^ 2) := by
      have : (t * a₁ ^ 2 + (1 - t) * b₁ ^ 2) * (t * a₂ ^ 2 + (1 - t) * b₂ ^ 2) -
          (t * a₁ * a₂ + (1 - t) * b₁ * b₂) ^ 2 =
          t * (1 - t) * (a₁ * b₂ - a₂ * b₁) ^ 2 := by ring
      nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁), mul_nonneg ht0 ht1']
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le hcs

theorem ell2_comb_diff_sq_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (a₁ a₂ b₁ b₂ : ℝ) :
    (Real.sqrt (t * a₁ ^ 2 + (1 - t) * b₁ ^ 2) -
      Real.sqrt (t * a₂ ^ 2 + (1 - t) * b₂ ^ 2)) ^ 2 ≤
      t * (a₁ - a₂) ^ 2 + (1 - t) * (b₁ - b₂) ^ 2 := by
  have ht1' : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hs1 := Real.sq_sqrt (show 0 ≤ t * a₁ ^ 2 + (1 - t) * b₁ ^ 2 by positivity)
  have hs2 := Real.sq_sqrt (show 0 ≤ t * a₂ ^ 2 + (1 - t) * b₂ ^ 2 by positivity)
  have hcs := ell2_comb_sq_sub_le ht0 ht1 a₁ a₂ b₁ b₂
  nlinarith

private lemma memLp_geodesicComb {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (u v : LogDirichletSpace E Ω hΩ) :
    MemLp (fun x ↦ Real.sqrt (t * (u x) ^ 2 + (1 - t) * (v x) ^ 2)) 2 (volume : Measure E) := by
  have ht1' : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hmeas : AEStronglyMeasurable
      (fun x ↦ Real.sqrt (t * (u x) ^ 2 + (1 - t) * (v x) ^ 2)) volume :=
    Real.continuous_sqrt.comp_aestronglyMeasurable
      ((((Lp.aestronglyMeasurable u.toLp).pow 2).const_mul t).add
        (((Lp.aestronglyMeasurable v.toLp).pow 2).const_mul (1 - t)))
  have hdom : MemLp (fun x ↦ ‖(u.toLp : E → ℝ) x‖ + ‖(v.toLp : E → ℝ) x‖) 2
      (volume : Measure E) :=
    (Lp.memLp u.toLp).norm.add (Lp.memLp v.toLp).norm
  refine hdom.mono' hmeas (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h1 : t * (u x) ^ 2 ≤ ‖(u.toLp : E → ℝ) x‖ ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs, ← coe_apply]; nlinarith [sq_nonneg (u x)]
  have h2 : (1 - t) * (v x) ^ 2 ≤ ‖(v.toLp : E → ℝ) x‖ ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs, ← coe_apply]; nlinarith [sq_nonneg (v x)]
  nlinarith [norm_nonneg ((u.toLp : E → ℝ) x), norm_nonneg ((v.toLp : E → ℝ) x)]

/-- Geodesic curve $\sigma_t(x) = \sqrt{t u(x)^2 + (1 - t) v(x)^2}$ in `LogDirichletSpace E Ω hΩ`
for $t \in [0, 1]$. -/
def geodesicComb {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (u v : LogDirichletSpace E Ω hΩ) : LogDirichletSpace E Ω hΩ :=
  let hmem := memLp_geodesicComb ht0 ht1 u v
  { toLp := hmem.toLp _
    ae_zero_outside := by
      filter_upwards [hmem.coeFn_toLp, u.ae_zero_outside, v.ae_zero_outside]
        with x hx hu hv hnot
      rw [hx, hu hnot, hv hnot]; simp
    eLogEnergy_lt_top := by
      rw [eLogEnergy_congr_ae hmem.coeFn_toLp]
      have ht1' : 0 ≤ 1 - t := sub_nonneg.mpr ht1
      let ν : Measure (E × E) := (volume : Measure E).prod (volume : Measure E)
      have hp : (volume : Measure (E × E)) = ν := Measure.volume_eq_prod E E
      have hmu : AEMeasurable (fun p : E × E ↦ ENNReal.ofReal
          ((u p.1 - u p.2) ^ 2 * logNearKernel E (p.1 - p.2))) ν := by
        have h1 := (aemeasurable_coe u).comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E))
            (ν := (volume : Measure E)))
        have h2 := (aemeasurable_coe u).comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E))
            (ν := (volume : Measure E)))
        exact ENNReal.measurable_ofReal.comp_aemeasurable
          (((h1.sub h2).pow_const 2).mul
            (measurable_logNearKernel.aemeasurable.comp_measurable measurable_sub))
      rw [eLogEnergy_def, hp]
      calc ∫⁻ p : E × E, ENNReal.ofReal
            ((Real.sqrt (t * (u p.1) ^ 2 + (1 - t) * (v p.1) ^ 2) -
              Real.sqrt (t * (u p.2) ^ 2 + (1 - t) * (v p.2) ^ 2)) ^ 2 *
                logNearKernel E (p.1 - p.2)) ∂ν
          ≤ ∫⁻ p : E × E, (ENNReal.ofReal ((u p.1 - u p.2) ^ 2 * logNearKernel E (p.1 - p.2)) +
              ENNReal.ofReal ((v p.1 - v p.2) ^ 2 * logNearKernel E (p.1 - p.2))) ∂ν := by
            refine lintegral_mono fun p ↦ ?_
            have hk := logNearKernel_nonneg (p.1 - p.2)
            have hnn1 : 0 ≤ (u p.1 - u p.2) ^ 2 * logNearKernel E (p.1 - p.2) :=
              mul_nonneg (sq_nonneg _) hk
            have hnn2 : 0 ≤ (v p.1 - v p.2) ^ 2 * logNearKernel E (p.1 - p.2) :=
              mul_nonneg (sq_nonneg _) hk
            rw [← ENNReal.ofReal_add hnn1 hnn2]
            refine ENNReal.ofReal_le_ofReal ?_
            have hd := ell2_comb_diff_sq_le ht0 ht1 (u p.1) (u p.2) (v p.1) (v p.2)
            have hle : t * (u p.1 - u p.2) ^ 2 + (1 - t) * (v p.1 - v p.2) ^ 2 ≤
                (u p.1 - u p.2) ^ 2 + (v p.1 - v p.2) ^ 2 := by
              nlinarith [sq_nonneg (u p.1 - u p.2), sq_nonneg (v p.1 - v p.2)]
            exact (mul_le_mul_of_nonneg_right (hd.trans hle) hk).trans_eq (add_mul _ _ _)
        _ = eLogEnergy E u + eLogEnergy E v := by
            rw [eLogEnergy_def, eLogEnergy_def, hp, lintegral_add_left' hmu]
        _ < ⊤ := ENNReal.add_lt_top.mpr ⟨u.eLogEnergy_lt_top, v.eLogEnergy_lt_top⟩ }

theorem coeFn_geodesicComb {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (u v : LogDirichletSpace E Ω hΩ) :
    (geodesicComb ht0 ht1 u v : E → ℝ) =ᵐ[volume]
      fun x ↦ Real.sqrt (t * (u x) ^ 2 + (1 - t) * (v x) ^ 2) := by
  rw [geodesicComb]
  exact (memLp_geodesicComb ht0 ht1 u v).coeFn_toLp

private lemma memLp_invTestFun (hΩ : Bornology.IsBounded Ω) {K B : ℝ≥0} (η : E → ℝ)
    (hη_lip : LipschitzWith K η) (hη_bdd : ∀ x, |η x| ≤ B) (hη_out : ∀ x, x ∉ Ω → η x = 0)
    (v : LogDirichletSpace E Ω hΩ) {ε : ℝ} (hε : 0 < ε) :
    MemLp (fun x ↦ (η x) ^ 2 / (max (v x) 0 + ε)) 2 (volume : Measure E) := by
  let hηSq_lip := lipschitzWith_sq_of_bounded hη_lip hη_bdd
  let hηSq_dir := ofLipschitz hΩ (fun x ↦ (η x) ^ 2) hηSq_lip
    (fun x hx ↦ by simp [hη_out x hx])
  have hmeas : AEStronglyMeasurable (fun x ↦ (η x) ^ 2 / (max (v x) 0 + ε)) volume :=
    ((((hη_lip.continuous.pow 2).measurable.aemeasurable).div
      (((aemeasurable_coe v).max aemeasurable_const).add aemeasurable_const)).aestronglyMeasurable)
  refine ((Lp.memLp hηSq_dir.toLp).norm.const_mul ε⁻¹).mono' hmeas ?_
  filter_upwards [coeFn_ofLipschitz hΩ (fun x ↦ (η x) ^ 2) hηSq_lip
    (fun x hx ↦ by simp [hη_out x hx])] with x hη_eq
  have hden : ε ≤ max (v x) 0 + ε := le_add_of_nonneg_left (le_max_right _ _)
  have hden_pos : 0 < max (v x) 0 + ε := lt_of_lt_of_le hε hden
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hden_pos.le), ← coe_apply, hη_eq,
    Real.norm_of_nonneg (sq_nonneg _), div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hε hden) (sq_nonneg _)

/-- Nonlocal Caccioppoli test function $\phi_\varepsilon(x) = \eta(x)^2 / (\max(v(x), 0) +
\varepsilon) \in \mathbb{H}(\Omega)$ associated with a bounded Lipschitz cutoff $\eta$ vanishing
outside $\Omega$, an element $v \in \mathbb{H}(\Omega)$, and $\varepsilon > 0$. -/
def invTestFun (hΩ : Bornology.IsBounded Ω) {K B : ℝ≥0} (η : E → ℝ)
    (hη_lip : LipschitzWith K η) (hη_bdd : ∀ x, |η x| ≤ B) (hη_out : ∀ x, x ∉ Ω → η x = 0)
    (v : LogDirichletSpace E Ω hΩ) {ε : ℝ} (hε : 0 < ε) : LogDirichletSpace E Ω hΩ :=
  let hmem := memLp_invTestFun hΩ η hη_lip hη_bdd hη_out v hε
  let ηSq : E → ℝ := fun x ↦ (η x) ^ 2
  let hηSq_lip := lipschitzWith_sq_of_bounded hη_lip hη_bdd
  let g : E → ℝ := fun x ↦ (η x) ^ 2 / (max (v x) 0 + ε)
  { toLp := hmem.toLp g
    ae_zero_outside := by
      filter_upwards [hmem.coeFn_toLp] with x hx hnot
      rw [hx]
      simp [hη_out x hnot]
    eLogEnergy_lt_top := by
      rw [eLogEnergy_congr_ae hmem.coeFn_toLp]
      have hpw : ∀ x y : E, |g x - g y| ≤
          ε⁻¹ * |ηSq x - ηSq y| + ((B : ℝ) ^ 2 / ε ^ 2) * |v x - v y| := by
        intro x y
        let vx := max (v x) 0 + ε
        let vy := max (v y) 0 + ε
        have hvx : ε ≤ vx := le_add_of_nonneg_left (le_max_right _ _)
        have hvy : ε ≤ vy := le_add_of_nonneg_left (le_max_right _ _)
        have hvx_pos : 0 < vx := lt_of_lt_of_le hε hvx
        have hvy_pos : 0 < vy := lt_of_lt_of_le hε hvy
        have hsplit : g x - g y = (ηSq x - ηSq y) / vx + ηSq y * (vy - vx) / (vx * vy) := by
          change ηSq x / vx - ηSq y / vy = _
          field_simp [hvx_pos.ne', hvy_pos.ne']; ring
        have hvy_sub : |vy - vx| ≤ |v x - v y| := by
          have hd := (LipschitzWith.id.max (LipschitzWith.const (0 : ℝ))).dist_le_mul (v y) (v x)
          simpa [vx, vy, Real.dist_eq, abs_sub_comm] using hd
        have hηy : ηSq y ≤ (B : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg (η y)) (hη_bdd y) 2
          simpa [ηSq, sq_abs] using this
        calc |g x - g y|
            ≤ |(ηSq x - ηSq y) / vx| + |ηSq y * (vy - vx) / (vx * vy)| := by
              rw [hsplit]; exact abs_add_le _ _
          _ = |ηSq x - ηSq y| / vx + ηSq y * |vy - vx| / (vx * vy) := by
              rw [abs_div, abs_of_pos hvx_pos, abs_div, abs_mul,
                abs_of_nonneg (sq_nonneg (η y)), abs_of_pos (mul_pos hvx_pos hvy_pos)]
          _ ≤ |ηSq x - ηSq y| / ε + (B : ℝ) ^ 2 * |v x - v y| / (ε * ε) := by gcongr
          _ = ε⁻¹ * |ηSq x - ηSq y| + ((B : ℝ) ^ 2 / ε ^ 2) * |v x - v y| := by ring
      let C₁ : ℝ := 2 * ε⁻¹ ^ 2
      let C₂ : ℝ := 2 * ((B : ℝ) ^ 2 / ε ^ 2) ^ 2
      let ν : Measure (E × E) := (volume : Measure E).prod (volume : Measure E)
      have hp : (volume : Measure (E × E)) = ν := Measure.volume_eq_prod E E
      have hm_η : AEMeasurable (fun p : E × E ↦ ENNReal.ofReal
          ((ηSq p.1 - ηSq p.2) ^ 2 * logNearKernel E (p.1 - p.2))) ν := by
        have h1 := hηSq_lip.continuous.measurable.aemeasurable.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E))
            (ν := (volume : Measure E)))
        have h2 := hηSq_lip.continuous.measurable.aemeasurable.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E))
            (ν := (volume : Measure E)))
        exact ENNReal.measurable_ofReal.comp_aemeasurable
          (((h1.sub h2).pow_const 2).mul
            (measurable_logNearKernel.aemeasurable.comp_measurable measurable_sub))
      have hm_v : AEMeasurable (fun p : E × E ↦ ENNReal.ofReal
          ((v p.1 - v p.2) ^ 2 * logNearKernel E (p.1 - p.2))) ν := by
        have h1 := (aemeasurable_coe v).comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E))
            (ν := (volume : Measure E)))
        have h2 := (aemeasurable_coe v).comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E))
            (ν := (volume : Measure E)))
        exact ENNReal.measurable_ofReal.comp_aemeasurable
          (((h1.sub h2).pow_const 2).mul
            (measurable_logNearKernel.aemeasurable.comp_measurable measurable_sub))
      rw [eLogEnergy_def, hp]
      calc ∫⁻ p : E × E, ENNReal.ofReal ((g p.1 - g p.2) ^ 2 * logNearKernel E (p.1 - p.2)) ∂ν
          ≤ ∫⁻ p : E × E, (ENNReal.ofReal C₁ * ENNReal.ofReal
                ((ηSq p.1 - ηSq p.2) ^ 2 * logNearKernel E (p.1 - p.2)) +
              ENNReal.ofReal C₂ * ENNReal.ofReal
                ((v p.1 - v p.2) ^ 2 * logNearKernel E (p.1 - p.2))) ∂ν := by
            refine lintegral_mono fun p ↦ ?_
            have hk := logNearKernel_nonneg (p.1 - p.2)
            have hc1 : 0 ≤ C₁ := by dsimp [C₁]; positivity
            have hc2 : 0 ≤ C₂ := by dsimp [C₂]; positivity
            have hnn1 : 0 ≤ C₁ * ((ηSq p.1 - ηSq p.2) ^ 2 * logNearKernel E (p.1 - p.2)) :=
              mul_nonneg hc1 (mul_nonneg (sq_nonneg _) hk)
            have hnn2 : 0 ≤ C₂ * ((v p.1 - v p.2) ^ 2 * logNearKernel E (p.1 - p.2)) :=
              mul_nonneg hc2 (mul_nonneg (sq_nonneg _) hk)
            rw [← ENNReal.ofReal_mul hc1, ← ENNReal.ofReal_mul hc2,
              ← ENNReal.ofReal_add hnn1 hnn2]
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 := pow_le_pow_left₀ (abs_nonneg _) (hpw p.1 p.2) 2
            rw [sq_abs] at h1
            have h2 : (ε⁻¹ * |ηSq p.1 - ηSq p.2| + ((B : ℝ) ^ 2 / ε ^ 2) * |v p.1 - v p.2|) ^ 2 ≤
                C₁ * (ηSq p.1 - ηSq p.2) ^ 2 + C₂ * (v p.1 - v p.2) ^ 2 := by
              dsimp [C₁, C₂]
              nlinarith [sq_nonneg (ε⁻¹ * |ηSq p.1 - ηSq p.2| -
                ((B : ℝ) ^ 2 / ε ^ 2) * |v p.1 - v p.2|),
                sq_abs (ηSq p.1 - ηSq p.2), sq_abs (v p.1 - v p.2)]
            exact (mul_le_mul_of_nonneg_right (h1.trans h2) hk).trans_eq (by ring)
        _ = ENNReal.ofReal C₁ * eLogEnergy E ηSq + ENNReal.ofReal C₂ * eLogEnergy E v := by
            rw [lintegral_add_left' (hm_η.const_mul _), lintegral_const_mul'' _ hm_η,
              lintegral_const_mul'' _ hm_v, eLogEnergy_def, eLogEnergy_def, hp]
        _ < ⊤ := ENNReal.add_lt_top.mpr
            ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
              (eLogEnergy_lt_top_of_lipschitz hΩ hηSq_lip (fun x hx ↦ by simp [ηSq, hη_out x hx])),
             ENNReal.mul_lt_top ENNReal.ofReal_lt_top v.eLogEnergy_lt_top⟩ }

theorem coeFn_invTestFun (hΩ : Bornology.IsBounded Ω) {K B : ℝ≥0} (η : E → ℝ)
    (hη_lip : LipschitzWith K η) (hη_bdd : ∀ x, |η x| ≤ B) (hη_out : ∀ x, x ∉ Ω → η x = 0)
    (v : LogDirichletSpace E Ω hΩ) {ε : ℝ} (hε : 0 < ε) :
    (invTestFun hΩ η hη_lip hη_bdd hη_out v hε : E → ℝ) =ᵐ[volume]
      fun x ↦ (η x) ^ 2 / (max (v x) 0 + ε) := by
  rw [invTestFun]
  exact (memLp_invTestFun hΩ η hη_lip hη_bdd hη_out v hε).coeFn_toLp

end Truncations

end LogDirichletSpace

end PaperLib.PDE
