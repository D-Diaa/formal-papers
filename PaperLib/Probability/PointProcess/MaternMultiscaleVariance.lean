module

public import PaperLib.Probability.PointProcess.DifferenceCalculus
public import PaperLib.Probability.PointProcess.MultiscaleVariance

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Multiscale Variance Inequality for Finite-Range Local Maps and Matérn Thinnings

Proves **Duerinckx–Gloria Proposition 3.3** unconditionally under standard Lean axioms on
`EuclideanSpace ℝ (Fin d)` via the Poisson Poincaré inequality: point supports, germ-grain unions,
an unconditional Poisson Poincaré inequality via clamp truncation, general unmarked/marked
finite-range local map multiscale variance bounds, Matérn Type I/II specializations, and witnesses.
Standard Lean axioms only.
-/

public section

open Filter MeasureTheory Set
open TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Point support, germ-grain unions, and finite-range locality -/

/-- The set of atoms `x` of a measure `μ` where `μ {x} ≠ 0`. -/
def measureSupportPts {E : Type*} [MeasurableSpace E] (μ : Measure E) : Set E := {x | μ {x} ≠ 0}

/-- Unfolding equality for `measureSupportPts`. -/
theorem measureSupportPts_def {E : Type*} [MeasurableSpace E] (μ : Measure E) :
    measureSupportPts μ = {x | μ {x} ≠ 0} := by rfl

/-- Membership characterization for `measureSupportPts`. -/
@[simp] theorem mem_measureSupportPts_iff {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (x : E) : x ∈ measureSupportPts μ ↔ μ {x} ≠ 0 := by rfl

/-- The zero measure has empty point support. -/
@[simp] theorem measureSupportPts_zero {E : Type*} [MeasurableSpace E] :
    measureSupportPts (0 : Measure E) = ∅ := by ext; simp

/-- Adding a Dirac mass at `x` inserts `x` into `measureSupportPts μ`. -/
theorem measureSupportPts_add_dirac {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    (μ : Measure E) (x : E) :
    measureSupportPts (μ + Measure.dirac x) = insert x (measureSupportPts μ) := by
  ext y; simp only [mem_measureSupportPts_iff, mem_insert_iff, add_apply,
    Measure.dirac_apply' x (measurableSet_singleton y)]
  by_cases hyx : y = x <;> [subst hyx; skip] <;> simp [*, Ne.symm]

/-- The point support of a single Dirac mass `Measure.dirac x` is `{x}`. -/
@[simp] theorem measureSupportPts_dirac {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    (x : E) : measureSupportPts (Measure.dirac x) = {x} := by
  simpa using measureSupportPts_add_dirac (0 : Measure E) x

/-- The germ-grain union `⋃ p ∈ C, (fun z ↦ p + z) '' O`. -/
def germGrainUnion {E : Type*} [Add E] (O C : Set E) : Set E := ⋃ p ∈ C, (fun z ↦ p + z) '' O

/-- Unfolding equality for `germGrainUnion`. -/
theorem germGrainUnion_def {E : Type*} [Add E] (O C : Set E) :
    germGrainUnion O C = ⋃ p ∈ C, (fun z ↦ p + z) '' O := by rfl

/-- Membership characterization for `germGrainUnion`. -/
@[simp] theorem mem_germGrainUnion_iff {E : Type*} [Add E] (O C : Set E) (y : E) :
    y ∈ germGrainUnion O C ↔ ∃ p ∈ C, ∃ z ∈ O, p + z = y := by simp [germGrainUnion_def]

/-- A germ-grain union with an empty center set is empty. -/
@[simp] theorem germGrainUnion_empty_right {E : Type*} [Add E] (O : Set E) :
    germGrainUnion O ∅ = ∅ := by ext; simp

/-- A germ-grain union with an empty grain is empty. -/
@[simp] theorem germGrainUnion_empty_left {E : Type*} [Add E] (C : Set E) :
    germGrainUnion ∅ C = ∅ := by ext; simp

/-- Monotonicity of `germGrainUnion` in the center set. -/
theorem germGrainUnion_mono_centers {E : Type*} [Add E] (O : Set E) {C₁ C₂ : Set E}
    (h : C₁ ⊆ C₂) : germGrainUnion O C₁ ⊆ germGrainUnion O C₂ := fun _ hy ↦ by
  rcases (mem_germGrainUnion_iff O C₁ _).mp hy with ⟨p, hp, z, hz, rfl⟩
  exact (mem_germGrainUnion_iff O C₂ _).mpr ⟨p, h hp, z, hz, rfl⟩

private lemma agreeOutside_iff_forall_not_mem {E : Type*} {B S S' : Set E} :
    AgreeOutside B S S' ↔ ∀ y, y ∉ B → (y ∈ S ↔ y ∈ S') := by
  rw [agreeOutside_iff, Set.ext_iff]
  exact ⟨fun h y hy ↦ by simpa [hy] using h y, fun h y ↦ by by_cases hy : y ∈ B <;> simp [hy, h]⟩

/-- Finite-range locality for `germGrainUnion`. -/
theorem agreeOutside_germGrainUnion {E : Type*} [NormedAddCommGroup E] {O : Set E} {r : ℝ}
    (hO : O ⊆ Metric.closedBall 0 r) {x : E} {R : ℝ} {C₁ C₂ : Set E}
    (hC : AgreeOutside (Metric.closedBall x R) C₁ C₂) :
    AgreeOutside (Metric.ball x (R + r + 1)) (germGrainUnion O C₁) (germGrainUnion O C₂) := by
  rw [agreeOutside_iff_forall_not_mem] at hC ⊢; intro y hy
  have hy_dist : R + r + 1 ≤ dist y x := by simpa [Metric.mem_ball, not_lt] using hy
  have hp_out : ∀ p z, z ∈ O → p + z = y → p ∉ Metric.closedBall x R := fun p z hz hpz hm ↦ by
    have hz_n : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hO hz
    have hyp : dist y p = ‖z‖ := by rw [← hpz, dist_eq_norm]; simp
    linarith [dist_triangle y p x, Metric.mem_closedBall.mp hm]
  simp only [mem_germGrainUnion_iff]
  exact ⟨fun ⟨p, hp, z, hz, hpz⟩ ↦ ⟨p, (hC p (hp_out p z hz hpz)).mp hp, z, hz, hpz⟩,
    fun ⟨p, hp, z, hz, hpz⟩ ↦ ⟨p, (hC p (hp_out p z hz hpz)).mpr hp, z, hz, hpz⟩⟩

/-- Inserting `x` into `C` changes `maternTypeIThinning R C` only inside
`Metric.closedBall x (max R 0)`. -/
theorem agreeOutside_maternTypeIThinning_insert {E : Type*} [PseudoMetricSpace E] (R : ℝ)
    (C : Set E) (x : E) : AgreeOutside (Metric.closedBall x (max R 0)) (maternTypeIThinning R C)
      (maternTypeIThinning R (insert x C)) := by
  rw [agreeOutside_iff_forall_not_mem]; intro z hz
  have hgt : max R 0 < dist z x := by simpa [Metric.mem_closedBall, not_le] using hz
  have hR : R < dist z x := lt_of_le_of_lt (le_max_left R 0) hgt
  have hzx : z ≠ x := fun h ↦ by subst h; rw [dist_self] at hgt; linarith [le_max_right R 0]
  simp only [mem_maternTypeIThinning_iff, mem_insert_iff]
  refine ⟨fun ⟨hzC, hfar⟩ ↦ ⟨Or.inr hzC, fun y hy hyz ↦ hy.elim
      (fun h ↦ by subst h; simpa [dist_comm] using hR) (fun hyC ↦ hfar y hyC hyz)⟩,
    fun ⟨hc, hfar⟩ ↦ hc.elim (fun h ↦ (hzx h).elim) fun hzC ↦
      ⟨hzC, fun y hyC hyz ↦ hfar y (Or.inr hyC) hyz⟩⟩

/-- Inserting `(x, t)` into `M` changes `maternTypeIIThinning R M` only inside
`Metric.closedBall x (max R 0)`. -/
theorem agreeOutside_maternTypeIIThinning_insert {E : Type*} [PseudoMetricSpace E] (R : ℝ)
    (M : Set (E × ℝ)) (x : E) (t : ℝ) : AgreeOutside (Metric.closedBall x (max R 0))
      (maternTypeIIThinning R M) (maternTypeIIThinning R (insert (x, t) M)) := by
  rw [agreeOutside_iff_forall_not_mem]; intro z hz
  have hgt : max R 0 < dist z x := by simpa [Metric.mem_closedBall, not_le] using hz
  have hR : R < dist z x := lt_of_le_of_lt (le_max_left R 0) hgt
  have hzx : z ≠ x := fun h ↦ by subst h; rw [dist_self] at hgt; linarith [le_max_right R 0]
  simp only [mem_maternTypeIIThinning_iff, mem_insert_iff, Prod.mk.injEq]
  refine ⟨fun ⟨s, hzs, hmin⟩ ↦ ⟨s, Or.inr hzs, fun y u hyu hyz hdist ↦ hyu.elim
      (fun h ↦ absurd (h.1 ▸ hdist) (not_le_of_gt hR)) (fun hM ↦ hmin y u hM hyz hdist)⟩,
    fun ⟨s, hs, hmin⟩ ↦ hs.elim (fun h ↦ (hzx h.1).elim) fun hzs ↦
      ⟨s, hzs, fun y u hyu hyz hdist ↦ hmin y u (Or.inr hyu) hyz hdist⟩⟩

/-! ### Unconditional Poisson Poincaré inequality -/

private lemma abs_clamp_sub_le (M : ℕ) (a b : ℝ) :
    |max (-(M : ℝ)) (min (M : ℝ) a) - max (-(M : ℝ)) (min (M : ℝ) b)| ≤ |a - b| := by
  have hmin := abs_min_sub_min_le_max (M : ℝ) a (M : ℝ) b
  have hmax := abs_max_sub_max_le_max (-(M : ℝ)) (min (M : ℝ) a) (-(M : ℝ)) (min (M : ℝ) b)
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg (a - b))] at hmin
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg (min (M : ℝ) a - min (M : ℝ) b))] at hmax
  exact hmax.trans hmin

/-- **Unconditional Poisson Poincaré inequality** in `ℝ≥0∞`: removes `MemLp 2` via clamp
truncation, Chebyshev mean localization, and Fatou's lemma. -/
theorem evariance_le_lintegral_addOneDiff_sq_of_measurable {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {F : Measure X → ℝ} (hF : Measurable F) :
    evariance (fun ω ↦ F (N ω)) P ≤ ∫⁻ x, ∫⁻ ω, ‖addOneDiff F x (N ω)‖ₑ ^ 2 ∂P ∂Λ := by
  let R := ∫⁻ x, ∫⁻ ω, ‖addOneDiff F x (N ω)‖ₑ ^ 2 ∂P ∂Λ
  by_cases hR : R = ⊤
  · rw [show (∫⁻ x, ∫⁻ ω, ‖addOneDiff F x (N ω)‖ₑ ^ 2 ∂P ∂Λ) = R from rfl, hR]; exact le_top
  let := hp.isProbabilityMeasure
  let F_M (M : ℕ) (ν : Measure X) : ℝ := max (-(M : ℝ)) (min (M : ℝ) (F ν))
  have hFM_meas (M : ℕ) : Measurable (F_M M) := measurable_const.max (measurable_const.min hF)
  have hFM_mem (M : ℕ) : MemLp (fun ω ↦ F_M M (N ω)) 2 P := MemLp.of_bound
    ((hFM_meas M).comp hp.measurable).aestronglyMeasurable M (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_le]; exact ⟨le_max_left _ _,
        max_le (by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]) (min_le_left _ _)⟩)
  have hM_bound (M : ℕ) : evariance (fun ω ↦ F_M M (N ω)) P ≤ R :=
    (hp.evariance_le_lintegral_addOneDiff_sq (hFM_meas M) (hFM_mem M)).trans
      (lintegral_mono fun x ↦ lintegral_mono fun ω ↦ by
        rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
        exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal
          (by simpa only [addOneDiff_apply] using abs_clamp_sub_le M _ _)) 2)
  let S_K (K : ℕ) : Set Ω := {ω | |F (N ω)| ≤ (K : ℝ)}
  have h_tend : Tendsto (fun K : ℕ ↦ P (S_K K)) atTop (𝓝 1) := by
    have hu : (⋃ K : ℕ, S_K K) = univ := by ext ω; simpa [S_K] using exists_nat_ge |F (N ω)|
    simpa [hu, Function.comp_def] using tendsto_measure_iUnion_atTop (s := S_K) (μ := P)
      (fun _ _ hij ω (hω : |F (N ω)| ≤ _) ↦ le_trans hω (Nat.cast_le.mpr hij))
  obtain ⟨K₀, hK₀⟩ := (h_tend.eventually (lt_mem_nhds (show (1 / 2 : ℝ≥0∞) < 1 by norm_num))).exists
  let c : ℝ≥0 := ⟨Real.sqrt (4 * R.toReal + 1), Real.sqrt_nonneg _⟩
  have hc_ne : c ≠ 0 := NNReal.coe_ne_zero.mp (Real.sqrt_pos.mpr (by positivity)).ne'
  have hc_sq : (c : ℝ) ^ 2 = 4 * R.toReal + 1 := Real.sq_sqrt (by positivity)
  have hR_div : R / (c : ℝ≥0∞) ^ 2 < 1 / 2 := by
    rw [← ENNReal.ofReal_toReal hR, show (c : ℝ≥0∞) ^ 2 = ENNReal.ofReal ((c : ℝ) ^ 2) by
        rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_pow (NNReal.coe_nonneg c)],
      ← ENNReal.ofReal_div_of_pos (by positivity), show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
        rw [← ENNReal.ofReal_one, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
          ← ENNReal.ofReal_div_of_pos two_pos],
      ENNReal.ofReal_lt_ofReal_iff (by norm_num), hc_sq, div_lt_iff₀ (by positivity)]
    linarith [ENNReal.toReal_nonneg (a := R)]
  have hmean_bdd (k : ℕ) : |P[fun ω ↦ F_M (K₀ + k) (N ω)]| ≤ (K₀ : ℝ) + c := by
    by_contra hgt; push Not at hgt; let M := K₀ + k
    have hsub : S_K K₀ ⊆ {ω | (c : ℝ) ≤ |F_M M (N ω) - P[fun ω' ↦ F_M M (N ω')]|} := fun ω hω ↦ by
      have hle : |F (N ω)| ≤ M := (hω : |F (N ω)| ≤ K₀).trans (Nat.cast_le.mpr (by omega))
      have hFM_eq : F_M M (N ω) = F (N ω) := by dsimp only [F_M]; rw [min_eq_right
        ((le_abs_self _).trans hle), max_eq_right (by linarith [neg_abs_le (F (N ω))])]
      have h1 := abs_sub_abs_le_abs_sub P[fun ω' ↦ F_M M (N ω')] (F_M M (N ω))
      rw [abs_sub_comm] at h1; change (c : ℝ) ≤ |F_M M (N ω) - P[fun ω' ↦ F_M M (N ω')]|
      linarith [(by rwa [hFM_eq] : |F_M M (N ω)| ≤ K₀)]
    exact lt_irrefl (1 / 2 : ℝ≥0∞) <| calc (1 / 2 : ℝ≥0∞) < P (S_K K₀) := hK₀
      _ ≤ P {ω | (c : ℝ) ≤ |F_M M (N ω) - P[fun ω' ↦ F_M M (N ω')]|} := measure_mono hsub
      _ ≤ evariance (fun ω ↦ F_M M (N ω)) P / (c : ℝ≥0∞) ^ 2 :=
          meas_ge_le_evariance_div_sq ((hFM_meas M).comp hp.measurable).aestronglyMeasurable hc_ne
      _ ≤ R / (c : ℝ≥0∞) ^ 2 := ENNReal.div_le_div_right (hM_bound M) _
      _ < 1 / 2 := hR_div
  obtain ⟨μ, _, φ, hφ_mono, hφ_tend⟩ := isCompact_Icc.tendsto_subseq (fun k ↦ abs_le.mp
    (hmean_bdd k) : ∀ k, P[fun ω ↦ F_M (K₀ + k) (N ω)] ∈ Icc (-((K₀ : ℝ) + c)) ((K₀ : ℝ) + c))
  have hf_meas (k : ℕ) : Measurable fun ω ↦
      ‖F_M (K₀ + φ k) (N ω) - P[fun ω' ↦ F_M (K₀ + φ k) (N ω')]‖ₑ ^ 2 :=
    ((((hFM_meas (K₀ + φ k)).comp hp.measurable).sub measurable_const).eNorm).pow_const 2
  have hpt : ∀ ω, Tendsto (fun k ↦ ‖F_M (K₀ + φ k) (N ω) - P[fun ω' ↦ F_M (K₀ + φ k) (N ω')]‖ₑ
      ^ 2) atTop (𝓝 (‖F (N ω) - μ‖ₑ ^ 2)) := fun ω ↦ by
    have hFM_ev : ∀ᶠ k in atTop, F_M (K₀ + φ k) (N ω) = F (N ω) := by
      obtain ⟨N₀, hN₀⟩ := exists_nat_ge |F (N ω)|
      filter_upwards [Filter.eventually_ge_atTop N₀] with k hk
      have hkφ : k ≤ φ k := hφ_mono.id_le k
      have hle : |F (N ω)| ≤ (K₀ + φ k : ℕ) := hN₀.trans (Nat.cast_le.mpr (by omega))
      dsimp only [F_M]; rw [min_eq_right ((le_abs_self _).trans hle),
        max_eq_right (by linarith [neg_abs_le (F (N ω))])]
    simpa only [Function.comp_def, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_pow (abs_nonneg _)]
      using (ENNReal.continuous_ofReal.tendsto _).comp
        (((tendsto_const_nhds.congr' (hFM_ev.mono fun _ h ↦ h.symm)).sub hφ_tend).abs.pow 2)
  have hfatou : ∫⁻ ω, ‖F (N ω) - μ‖ₑ ^ 2 ∂P ≤ R := by
    rw [show (fun ω ↦ ‖F (N ω) - μ‖ₑ ^ 2) = fun ω ↦ liminf (fun k ↦
        ‖F_M (K₀ + φ k) (N ω) - P[fun ω' ↦ F_M (K₀ + φ k) (N ω')]‖ₑ ^ 2) atTop from
      funext fun ω ↦ (hpt ω).liminf_eq.symm]
    exact (lintegral_liminf_le hf_meas).trans
      (liminf_le_of_frequently_le' (Eventually.of_forall fun k ↦ hM_bound (K₀ + φ k)).frequently)
  have hm : AEStronglyMeasurable (fun ω ↦ F (N ω) - μ) P :=
    ((hF.comp hp.measurable).sub measurable_const).aestronglyMeasurable
  have hsub_mem : MemLp (fun ω ↦ F (N ω) - μ) 2 P :=
    (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hm).mpr
      (by simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using
        hfatou.trans_lt (lt_top_iff_ne_top.mpr hR))
  exact hp.evariance_le_lintegral_addOneDiff_sq hF
    (by convert hsub_mem.add (memLp_const μ) using 1; ext; simp)

/-! ### General finite-range local map multiscale variance inequality -/

/-- Explicit exponential-decay constant `max (max R₀ 1) (3 * lam * (max R₀ 1 + 1) ^ d)`. -/
noncomputable def multiscaleDecayConst (d : ℕ) (lam R₀ : ℝ) : ℝ :=
  max (max R₀ 1) (3 * lam * (max R₀ 1 + 1) ^ d)

/-- Unfolding equality for `multiscaleDecayConst`. -/
theorem multiscaleDecayConst_def (d : ℕ) (lam R₀ : ℝ) :
    multiscaleDecayConst d lam R₀ = max (max R₀ 1) (3 * lam * (max R₀ 1 + 1) ^ d) := by rfl

/-- `multiscaleDecayConst` is at least `1`. -/
theorem one_le_multiscaleDecayConst (d : ℕ) (lam R₀ : ℝ) : 1 ≤ multiscaleDecayConst d lam R₀ :=
  (le_max_right R₀ 1).trans (le_max_left _ _)

/-- `multiscaleDecayConst` is strictly positive. -/
theorem multiscaleDecayConst_pos (d : ℕ) (lam R₀ : ℝ) : 0 < multiscaleDecayConst d lam R₀ :=
  lt_of_lt_of_le zero_lt_one (one_le_multiscaleDecayConst d lam R₀)

/-- The exponential weight built from `multiscaleDecayConst` has exponential decay on `[0, ∞)`. -/
theorem hasExpDecayWeight_multiscaleDecayConst (d : ℕ) (lam R₀ : ℝ) : HasExpDecayWeight (fun r ↦
    multiscaleDecayConst d lam R₀ * Real.exp (-r / multiscaleDecayConst d lam R₀)) :=
  hasExpDecayWeight_exp_decay _ (multiscaleDecayConst_pos d lam R₀)

/-- Monotonicity of `SatisfiesMultiscaleVariance` with respect to enlarging `𝒜`. -/
theorem SatisfiesMultiscaleVariance.mono_admissible {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {S : Ω → Set (EuclideanSpace ℝ (Fin d))}
    {𝒜₁ 𝒜₂ : Set (Set (EuclideanSpace ℝ (Fin d)))} {π : ℝ → ℝ}
    (h : SatisfiesMultiscaleVariance P S 𝒜₁ π) (h𝒜 : 𝒜₁ ⊆ 𝒜₂) :
    SatisfiesMultiscaleVariance P S 𝒜₂ π := by
  rw [satisfiesMultiscaleVariance_iff] at h ⊢; intro F hF
  refine (h F hF).trans (lintegral_mono fun _ ↦ lintegral_mono fun _ ↦ lintegral_mono fun _ ↦
    mul_le_mul_of_nonneg_right (pow_le_pow_left' ?_ 2) bot_le)
  rw [ennOscillationOn_def, ennOscillationOn_def]
  exact iSup₂_le fun S' hS' ↦ iSup₂_le fun S'' hS'' ↦
    le_iSup₂_of_le S' ⟨h𝒜 hS'.1, hS'.2⟩ (le_iSup₂_of_le S'' ⟨h𝒜 hS''.1, hS''.2⟩ le_rfl)

private lemma ofReal_lam_le_scale_weight {d : ℕ} {lam R₀ l : ℝ} (hlam : 0 ≤ lam)
    (hl : l ∈ Ioo (max R₀ 1) (max R₀ 1 + 1)) : ENNReal.ofReal lam ≤ ENNReal.ofReal (l ^ (-(d : ℝ))
      * (multiscaleDecayConst d lam R₀ * Real.exp (-(l - 1) / multiscaleDecayConst d lam R₀))) := by
  set R₁ := max R₀ 1; set C := multiscaleDecayConst d lam R₀
  have hl_pos : 0 < l := zero_lt_one.trans (lt_of_le_of_lt (le_max_right R₀ 1) hl.1)
  have hC_pos : 0 < C := multiscaleDecayConst_pos d lam R₀
  have hpow : ((R₁ + 1) ^ d : ℝ)⁻¹ ≤ l ^ (-(d : ℝ)) := by
    rw [Real.rpow_neg hl_pos.le, Real.rpow_natCast]
    exact (inv_le_inv₀ (pow_pos (by linarith [le_max_right R₀ 1]) d) (pow_pos hl_pos d)).mpr
      (pow_le_pow_left₀ hl_pos.le hl.2.le d)
  have hexp_ge : (1 / 3 : ℝ) ≤ Real.exp (-(l - 1) / C) := by
    have hdiv : -(1 : ℝ) ≤ -(l - 1) / C := by
      rw [le_div_iff₀ hC_pos]; have hRC : R₁ ≤ C := le_max_left _ _; linarith [hl.2]
    refine le_trans ?_ (Real.exp_le_exp.mpr hdiv); rw [Real.exp_neg, one_div]
    exact (inv_le_inv₀ (by norm_num) (Real.exp_pos 1)).mpr
      (lt_trans Real.exp_one_lt_d9 (by norm_num)).le
  have hR₁_ne : ((R₁ + 1) ^ d : ℝ) ≠ 0 := pow_ne_zero d (by linarith [le_max_right R₀ 1])
  refine ENNReal.ofReal_le_ofReal <| calc
    lam = ((R₁ + 1) ^ d : ℝ)⁻¹ * (3 * lam * (R₁ + 1) ^ d * (1 / 3)) := by field_simp [hR₁_ne]
    _ ≤ l ^ (-(d : ℝ)) * (C * Real.exp (-(l - 1) / C)) := mul_le_mul hpow (mul_le_mul
        (le_max_right _ _) hexp_ge (by norm_num) hC_pos.le) (by positivity)
        (Real.rpow_nonneg hl_pos.le _)

private lemma spatial_scale_reduction {d : ℕ} (lam R₀ : ℝ) (hlam : 0 ≤ lam)
    (𝒜 : Set (Set (EuclideanSpace ℝ (Fin d)))) (F : Set (EuclideanSpace ℝ (Fin d)) → ℝ)
    (T : Set (EuclideanSpace ℝ (Fin d))) : (∫⁻ x : EuclideanSpace ℝ (Fin d),
      (ennOscillationOn 𝒜 (Metric.ball x R₀) F T) ^ 2 * ENNReal.ofReal lam ∂volume) ≤
    ∫⁻ l in Ioi (1 : ℝ), ∫⁻ x : EuclideanSpace ℝ (Fin d), (ennOscillationOn 𝒜 (Metric.ball x l) F T)
      ^ 2 * ENNReal.ofReal (l ^ (-(d : ℝ)) * (multiscaleDecayConst d lam R₀ *
        Real.exp (-(l - 1) / multiscaleDecayConst d lam R₀))) ∂volume ∂volume := by
  set R₁ := max R₀ 1
  have hvol : (volume : Measure ℝ) (Ioo R₁ (R₁ + 1)) = 1 := by rw [Real.volume_Ioo]; norm_num
  rw [show (∫⁻ x : EuclideanSpace ℝ (Fin d), (ennOscillationOn 𝒜 (Metric.ball x R₀) F T) ^ 2 *
      ENNReal.ofReal lam ∂volume) = ∫⁻ _ in Ioo R₁ (R₁ + 1), ∫⁻ x : EuclideanSpace ℝ (Fin d),
      (ennOscillationOn 𝒜 (Metric.ball x R₀) F T) ^ 2 * ENNReal.ofReal lam ∂volume ∂volume by
    rw [setLIntegral_const, hvol, mul_one]]
  refine (setLIntegral_mono' measurableSet_Ioo fun l hl ↦ lintegral_mono fun x ↦ mul_le_mul
    (pow_le_pow_left' (ennOscillationOn_mono (Metric.ball_subset_ball
      ((le_max_left R₀ 1).trans hl.1.le))) 2) (ofReal_lam_le_scale_weight hlam hl) bot_le
      bot_le).trans (lintegral_mono_set fun l hl ↦ lt_of_le_of_lt (le_max_right R₀ 1) hl.1)

private lemma sigmaFinite_ofReal_smul_volume {d : ℕ} (lam : ℝ) :
    SigmaFinite (ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
  rw [show ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin d))) =
      lam.toNNReal • (volume : Measure (EuclideanSpace ℝ (Fin d))) from by
    ext s _; change ENNReal.ofReal lam * volume s = (lam.toNNReal : ℝ≥0∞) * volume s; rfl]
  exact SMul.sigmaFinite lam.toNNReal

private lemma nnreal_smul_eq_ofReal_smul {d : ℕ} (lam : ℝ≥0) :
    lam • (volume : Measure (EuclideanSpace ℝ (Fin d))) = ENNReal.ofReal (lam : ℝ) • volume := by
  ext s _; change (lam : ℝ≥0∞) * volume s = ENNReal.ofReal (lam : ℝ) * volume s
  rw [ENNReal.ofReal_coe_nnreal]

/-- **Unmarked finite-range local map multiscale variance (`evariance`)**. -/
theorem evariance_le_of_local_poisson {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin d))} {lam : ℝ} (hlam : 0 ≤ lam)
    (hp : IsPoissonRandomMeasure P N (ENNReal.ofReal lam • (volume : Measure _)))
    (S : Measure (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d)))
    (𝒜 : Set (Set (EuclideanSpace ℝ (Fin d)))) (R₀ : ℝ) (hS : ∀ μ, S μ ∈ 𝒜)
    (hloc : ∀ μ x, AgreeOutside (Metric.ball x R₀) (S μ) (S (μ + Measure.dirac x)))
    {F : Set (EuclideanSpace ℝ (Fin d)) → ℝ} (hF : Measurable (F ∘ S)) :
    evariance (fun ω ↦ F (S (N ω))) P ≤ ∫⁻ ω, ∫⁻ l in Ioi (1 : ℝ), ∫⁻ x : EuclideanSpace ℝ (Fin d),
      (ennOscillationOn 𝒜 (Metric.ball x l) F (S (N ω))) ^ 2 * ENNReal.ofReal (l ^ (-(d : ℝ)) *
        (multiscaleDecayConst d lam R₀ * Real.exp (-(l - 1) / multiscaleDecayConst d lam R₀)))
      ∂volume ∂volume ∂P := by
  let : SigmaFinite (ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
    sigmaFinite_ofReal_smul_volume lam
  let := hp.isProbabilityMeasure
  have hm : Measurable (Function.uncurry fun x (ω : Ω) ↦ ‖addOneDiff (F ∘ S) x (N ω)‖ₑ ^ 2) :=
    (((Measurable.addOneDiff hF).comp
      (measurable_fst.prodMk (hp.measurable.comp measurable_snd))).eNorm).pow_const 2
  have hswap : (∫⁻ x, ∫⁻ ω, ‖addOneDiff (F ∘ S) x (N ω)‖ₑ ^ 2 ∂P
        ∂(ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin d))))) =
      ∫⁻ ω, ∫⁻ x, ‖addOneDiff (F ∘ S) x (N ω)‖ₑ ^ 2
        ∂(ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin d)))) ∂P :=
    lintegral_lintegral_swap hm.aemeasurable
  refine (evariance_le_lintegral_addOneDiff_sq_of_measurable hp hF).trans
    (hswap ▸ lintegral_mono fun ω ↦ ?_)
  rw [lintegral_smul_measure, smul_eq_mul,
    ← lintegral_const_mul' (ENNReal.ofReal lam) _ ENNReal.ofReal_ne_top]
  refine (lintegral_mono fun x ↦ ?_).trans (spatial_scale_reduction lam R₀ hlam 𝒜 F (S (N ω)))
  rw [mul_comm (ENNReal.ofReal lam), Real.eNorm_eq_ofReal_abs, addOneDiff_apply]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left' (ofReal_abs_sub_le_ennOscillationOn (hS _) (hS _) (hloc (N ω) x)) 2) bot_le

/-- Unmarked finite-range local map multiscale variance on any canonical space `(P, id)`. -/
theorem satisfiesMultiscaleVariance_of_isPoissonRandomMeasure_id {d : ℕ}
    {P : Measure (Measure (EuclideanSpace ℝ (Fin d)))} {lam : ℝ} (hlam : 0 ≤ lam)
    (hp : IsPoissonRandomMeasure P id (ENNReal.ofReal lam • (volume : Measure _)))
    (S : Measure (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d)))
    (𝒜 : Set (Set (EuclideanSpace ℝ (Fin d)))) (R₀ : ℝ) (hS : ∀ μ, S μ ∈ 𝒜)
    (hloc : ∀ μ x, AgreeOutside (Metric.ball x R₀) (S μ) (S (μ + Measure.dirac x))) :
    SatisfiesMultiscaleVariance P S 𝒜 (fun r ↦
      multiscaleDecayConst d lam R₀ * Real.exp (-r / multiscaleDecayConst d lam R₀)) := by
  rw [satisfiesMultiscaleVariance_iff]; intro F hF
  simpa using evariance_le_of_local_poisson hlam hp S 𝒜 R₀ hS hloc hF

/-- Unmarked finite-range local map multiscale variance under `(lam • volume).poissonLaw`. -/
theorem satisfiesMultiscaleVariance_poissonLaw_of_local {d : ℕ} (lam : ℝ≥0)
    (S : Measure (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d)))
    (𝒜 : Set (Set (EuclideanSpace ℝ (Fin d)))) (R₀ : ℝ) (hS : ∀ μ, S μ ∈ 𝒜)
    (hloc : ∀ μ x, AgreeOutside (Metric.ball x R₀) (S μ) (S (μ + Measure.dirac x))) :
    SatisfiesMultiscaleVariance ((lam • (volume : Measure (EuclideanSpace ℝ (Fin d)))).poissonLaw)
      S 𝒜 (fun r ↦
        multiscaleDecayConst d lam R₀ * Real.exp (-r / multiscaleDecayConst d lam R₀)) :=
  satisfiesMultiscaleVariance_of_isPoissonRandomMeasure_id (NNReal.coe_nonneg lam)
    (by rw [← nnreal_smul_eq_ofReal_smul]; exact isPoissonRandomMeasure_poissonLaw _) S 𝒜 R₀ hS hloc

/-- Bochner-integral bridge for the unmarked finite-range local map multiscale variance
inequality on a general Poisson random measure `(P, N)`. -/
theorem variance_le_integral_of_local_poisson {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d))} {lam : ℝ} (hlam : 0 ≤ lam)
    (hp : IsPoissonRandomMeasure P N (ENNReal.ofReal lam • (volume : Measure _)))
    (S : Measure (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d)))
    (𝒜 : Set (Set (EuclideanSpace ℝ (Fin d)))) (R₀ : ℝ) (hS : ∀ μ, S μ ∈ 𝒜)
    (hloc : ∀ μ x, AgreeOutside (Metric.ball x R₀) (S μ) (S (μ + Measure.dirac x)))
    {F : Set (EuclideanSpace ℝ (Fin d)) → ℝ} (hF : Measurable (F ∘ S))
    (hU : BddAbove (F '' 𝒜)) (hL : BddBelow (F '' 𝒜))
    (hintX : ∀ ω, ∀ l ∈ Ioi (1 : ℝ), Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (setOscillationOn 𝒜 (Metric.ball x l) F (S (N ω))) ^ 2 * (l ^ (-(d : ℝ)) *
        (multiscaleDecayConst d lam R₀ * Real.exp (-(l - 1) / multiscaleDecayConst d lam R₀))))
      volume) (hintL : ∀ ω, IntegrableOn (fun l : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin d),
      (setOscillationOn 𝒜 (Metric.ball x l) F (S (N ω))) ^ 2 * (l ^ (-(d : ℝ)) *
        (multiscaleDecayConst d lam R₀ * Real.exp (-(l - 1) / multiscaleDecayConst d lam R₀)))
      ∂volume) (Ioi (1 : ℝ)) volume) (hintΩ : Integrable (fun ω ↦ ∫ l in Ioi (1 : ℝ),
      ∫ x : EuclideanSpace ℝ (Fin d), (setOscillationOn 𝒜 (Metric.ball x l) F (S (N ω))) ^ 2 *
        (l ^ (-(d : ℝ)) * (multiscaleDecayConst d lam R₀ *
          Real.exp (-(l - 1) / multiscaleDecayConst d lam R₀))) ∂volume ∂volume) P) :
    variance (fun ω ↦ F (S (N ω))) P ≤ ∫ ω, ∫ l in Ioi (1 : ℝ), ∫ x : EuclideanSpace ℝ (Fin d),
      (setOscillationOn 𝒜 (Metric.ball x l) F (S (N ω))) ^ 2 * (l ^ (-(d : ℝ)) *
        (multiscaleDecayConst d lam R₀ * Real.exp (-(l - 1) / multiscaleDecayConst d lam R₀)))
      ∂volume ∂volume ∂P := by
  let π : ℝ → ℝ := fun r ↦
    multiscaleDecayConst d lam R₀ * Real.exp (-r / multiscaleDecayConst d lam R₀)
  have hnn : ∀ ω, ∀ l ∈ Ioi (1 : ℝ), ∀ x, 0 ≤ (setOscillationOn 𝒜 (Metric.ball x l) F (S (N ω)))
      ^ 2 * (l ^ (-(d : ℝ)) * π (l - 1)) := fun _ _ hl _ ↦ mul_nonneg (sq_nonneg _)
    (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hl.le) _)
      (mul_nonneg (multiscaleDecayConst_pos d lam R₀).le (Real.exp_nonneg _)))
  have houter : (∫⁻ ω, ∫⁻ l in Ioi (1 : ℝ), ∫⁻ x : EuclideanSpace ℝ (Fin d),
        (ennOscillationOn 𝒜 (Metric.ball x l) F (S (N ω))) ^ 2 *
          ENNReal.ofReal (l ^ (-(d : ℝ)) * π (l - 1)) ∂volume ∂volume ∂P) = ENNReal.ofReal (∫ ω,
        ∫ l in Ioi (1 : ℝ), ∫ x : EuclideanSpace ℝ (Fin d), (setOscillationOn 𝒜 (Metric.ball x l) F
          (S (N ω))) ^ 2 * (l ^ (-(d : ℝ)) * π (l - 1)) ∂volume ∂volume ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hintΩ (Eventually.of_forall fun ω ↦
      setIntegral_nonneg measurableSet_Ioi fun l hl ↦ integral_nonneg (hnn ω l hl))]
    refine lintegral_congr fun ω ↦ ?_
    rw [ofReal_integral_eq_lintegral_ofReal (hintL ω)
      ((ae_restrict_mem measurableSet_Ioi).mono fun l hl ↦ integral_nonneg (hnn ω l hl))]
    refine lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun l hl ↦ ?_)
    dsimp only; rw [ofReal_integral_eq_lintegral_ofReal (hintX ω l hl)
      (Eventually.of_forall (hnn ω l hl))]
    refine lintegral_congr fun x ↦ ?_
    have hU' : BddAbove (F '' {T ∈ 𝒜 | AgreeOutside (Metric.ball x l) (S (N ω)) T}) :=
      hU.mono (image_mono fun _ hT ↦ hT.1)
    have hL' : BddBelow (F '' {T ∈ 𝒜 | AgreeOutside (Metric.ball x l) (S (N ω)) T}) :=
      hL.mono (image_mono fun _ hT ↦ hT.1)
    rw [ennOscillationOn_eq_ofReal_setOscillationOn (hS _) hU' hL',
      ← ENNReal.ofReal_pow (setOscillationOn_nonneg (hS _) hU' hL') 2,
      ← ENNReal.ofReal_mul (sq_nonneg _)]
  have hev := evariance_le_of_local_poisson hlam hp S 𝒜 R₀ hS hloc hF
  rw [houter] at hev; rw [variance]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hev).trans_eq (ENNReal.toReal_ofReal
    (integral_nonneg fun ω ↦ setIntegral_nonneg measurableSet_Ioi fun l hl ↦
      integral_nonneg (hnn ω l hl)))

/-- **Marked finite-range local map multiscale variance (`evariance`)**. -/
theorem evariance_le_of_local_marked_poisson {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    {d : ℕ} {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × M)} {lam : ℝ}
    (hlam : 0 ≤ lam) {μ_mark : Measure M} [IsProbabilityMeasure μ_mark] (hp :
      IsPoissonRandomMeasure P N ((ENNReal.ofReal lam • (volume : Measure _)).prod μ_mark))
    (S : Measure (EuclideanSpace ℝ (Fin d) × M) → Set (EuclideanSpace ℝ (Fin d)))
    (𝒜 : Set (Set (EuclideanSpace ℝ (Fin d)))) (R₀ : ℝ) (hS : ∀ μ, S μ ∈ 𝒜)
    (hloc : ∀ μ x t, AgreeOutside (Metric.ball x R₀) (S μ) (S (μ + Measure.dirac (x, t))))
    {F : Set (EuclideanSpace ℝ (Fin d)) → ℝ} (hF : Measurable (F ∘ S)) :
    evariance (fun ω ↦ F (S (N ω))) P ≤ ∫⁻ ω, ∫⁻ l in Ioi (1 : ℝ), ∫⁻ x : EuclideanSpace ℝ (Fin d),
      (ennOscillationOn 𝒜 (Metric.ball x l) F (S (N ω))) ^ 2 * ENNReal.ofReal (l ^ (-(d : ℝ)) *
        (multiscaleDecayConst d lam R₀ * Real.exp (-(l - 1) / multiscaleDecayConst d lam R₀)))
      ∂volume ∂volume ∂P := by
  let : SigmaFinite (ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
    sigmaFinite_ofReal_smul_volume lam
  let := hp.isProbabilityMeasure
  have hm : Measurable (Function.uncurry fun p (ω : Ω) ↦ ‖addOneDiff (F ∘ S) p (N ω)‖ₑ ^ 2) :=
    (((Measurable.addOneDiff hF).comp
      (measurable_fst.prodMk (hp.measurable.comp measurable_snd))).eNorm).pow_const 2
  have hswap : (∫⁻ p, ∫⁻ ω, ‖addOneDiff (F ∘ S) p (N ω)‖ₑ ^ 2 ∂P
        ∂((ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin d)))).prod μ_mark)) =
      ∫⁻ ω, ∫⁻ p, ‖addOneDiff (F ∘ S) p (N ω)‖ₑ ^ 2
        ∂((ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin d)))).prod μ_mark) ∂P :=
    lintegral_lintegral_swap hm.aemeasurable
  refine (evariance_le_lintegral_addOneDiff_sq_of_measurable hp hF).trans
    (hswap ▸ lintegral_mono fun ω ↦ ?_)
  have hm_p : Measurable fun p : EuclideanSpace ℝ (Fin d) × M ↦ ‖addOneDiff (F ∘ S) p (N ω)‖ₑ ^ 2 :=
    (((Measurable.addOneDiff hF).comp (measurable_id.prodMk measurable_const)).eNorm).pow_const 2
  rw [lintegral_prod _ hm_p.aemeasurable]
  have h_mark_le : ∀ x : EuclideanSpace ℝ (Fin d), ∫⁻ t : M,
      ‖addOneDiff (F ∘ S) (x, t) (N ω)‖ₑ ^ 2 ∂μ_mark ≤
        (ennOscillationOn 𝒜 (Metric.ball x R₀) F (S (N ω))) ^ 2 := fun x ↦ by
    refine (lintegral_mono fun t ↦ pow_le_pow_left' ?_ 2).trans_eq
      (by rw [lintegral_const, measure_univ, mul_one])
    rw [Real.eNorm_eq_ofReal_abs, addOneDiff_apply]
    exact ofReal_abs_sub_le_ennOscillationOn (hS _) (hS _) (hloc (N ω) x t)
  refine (lintegral_mono h_mark_le).trans ?_
  rw [lintegral_smul_measure, smul_eq_mul,
    ← lintegral_const_mul' (ENNReal.ofReal lam) _ ENNReal.ofReal_ne_top]
  simp_rw [mul_comm (ENNReal.ofReal lam)]; exact spatial_scale_reduction lam R₀ hlam 𝒜 F (S (N ω))

/-- Marked finite-range local map multiscale variance on `(P, id)`. -/
theorem satisfiesMultiscaleVariance_of_isPoissonRandomMeasure_marked_id {M : Type*}
    [MeasurableSpace M] {d : ℕ} {P : Measure (Measure (EuclideanSpace ℝ (Fin d) × M))}
    {lam : ℝ} (hlam : 0 ≤ lam) {μ_mark : Measure M} [IsProbabilityMeasure μ_mark]
    (hp : IsPoissonRandomMeasure P id ((ENNReal.ofReal lam • (volume : Measure _)).prod μ_mark))
    (S : Measure (EuclideanSpace ℝ (Fin d) × M) → Set (EuclideanSpace ℝ (Fin d)))
    (𝒜 : Set (Set (EuclideanSpace ℝ (Fin d)))) (R₀ : ℝ) (hS : ∀ μ, S μ ∈ 𝒜)
    (hloc : ∀ μ x t, AgreeOutside (Metric.ball x R₀) (S μ) (S (μ + Measure.dirac (x, t)))) :
    SatisfiesMultiscaleVariance P S 𝒜 (fun r ↦
      multiscaleDecayConst d lam R₀ * Real.exp (-r / multiscaleDecayConst d lam R₀)) := by
  rw [satisfiesMultiscaleVariance_iff]; intro F hF
  simpa using evariance_le_of_local_marked_poisson hlam hp S 𝒜 R₀ hS hloc hF

/-- Marked finite-range local map multiscale variance under
`((lam • volume).prod μ_mark).poissonLaw`. -/
theorem satisfiesMultiscaleVariance_poissonLaw_of_local_marked {M : Type*} [MeasurableSpace M]
    {d : ℕ} (lam : ℝ≥0) {μ_mark : Measure M} [IsProbabilityMeasure μ_mark]
    (S : Measure (EuclideanSpace ℝ (Fin d) × M) → Set (EuclideanSpace ℝ (Fin d)))
    (𝒜 : Set (Set (EuclideanSpace ℝ (Fin d)))) (R₀ : ℝ) (hS : ∀ μ, S μ ∈ 𝒜)
    (hloc : ∀ μ x t, AgreeOutside (Metric.ball x R₀) (S μ) (S (μ + Measure.dirac (x, t)))) :
    SatisfiesMultiscaleVariance
      (((lam • (volume : Measure (EuclideanSpace ℝ (Fin d)))).prod μ_mark).poissonLaw) S 𝒜
      (fun r ↦ multiscaleDecayConst d lam R₀ * Real.exp (-r / multiscaleDecayConst d lam R₀)) :=
  satisfiesMultiscaleVariance_of_isPoissonRandomMeasure_marked_id (NNReal.coe_nonneg lam)
    (by rw [← nnreal_smul_eq_ofReal_smul]; exact isPoissonRandomMeasure_poissonLaw _) S 𝒜 R₀ hS hloc

/-! ### Duerinckx–Gloria Proposition 3.3 for Matérn Type I and Type II thinnings -/

private lemma maternTypeI_local_ball {d : ℕ} (R : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : AgreeOutside (Metric.ball x (max R 0 + 1))
      (maternTypeIThinning R (measureSupportPts μ))
      (maternTypeIThinning R (measureSupportPts (μ + Measure.dirac x))) :=
  measureSupportPts_add_dirac μ x ▸ agreeOutside_mono (Metric.closedBall_subset_ball (lt_add_one _))
    (agreeOutside_maternTypeIThinning_insert R (measureSupportPts μ) x)

private lemma maternTypeII_local_ball {d : ℕ} (R : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : AgreeOutside (Metric.ball x (max R 0 + 1))
      (maternTypeIIThinning R (measureSupportPts μ))
      (maternTypeIIThinning R (measureSupportPts (μ + Measure.dirac (x, t)))) :=
  measureSupportPts_add_dirac μ (x, t) ▸ agreeOutside_mono
    (Metric.closedBall_subset_ball (lt_add_one _))
    (agreeOutside_maternTypeIIThinning_insert R (measureSupportPts μ) x t)

private lemma maternTypeI_germGrain_local_ball {d : ℕ} (R : ℝ) {O : Set (EuclideanSpace ℝ (Fin d))}
    {r : ℝ} (hO : O ⊆ Metric.closedBall 0 r) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : AgreeOutside (Metric.ball x (max R 0 + r + 1))
      (germGrainUnion O (maternTypeIThinning R (measureSupportPts μ)))
      (germGrainUnion O (maternTypeIThinning R (measureSupportPts (μ + Measure.dirac x)))) :=
  measureSupportPts_add_dirac μ x ▸ agreeOutside_germGrainUnion hO
    (agreeOutside_maternTypeIThinning_insert R (measureSupportPts μ) x)

private lemma maternTypeII_germGrain_local_ball {d : ℕ} (R : ℝ)
    {O : Set (EuclideanSpace ℝ (Fin d))} {r : ℝ} (hO : O ⊆ Metric.closedBall 0 r)
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    AgreeOutside (Metric.ball x (max R 0 + r + 1))
      (germGrainUnion O (maternTypeIIThinning R (measureSupportPts μ)))
      (germGrainUnion O (maternTypeIIThinning R (measureSupportPts (μ + Measure.dirac (x, t))))) :=
  measureSupportPts_add_dirac μ (x, t) ▸ agreeOutside_germGrainUnion hO
    (agreeOutside_maternTypeIIThinning_insert R (measureSupportPts μ) x t)

/-- **Duerinckx–Gloria Proposition 3.3 (Matérn Type I centers, `evariance` form)**. -/
theorem maternTypeI_evariance_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin d))} {lam : ℝ} (hlam : 0 ≤ lam)
    (hp : IsPoissonRandomMeasure P N (ENNReal.ofReal lam • (volume : Measure _))) (R : ℝ)
    (𝒜 : Set (Set (EuclideanSpace ℝ (Fin d)))) (h𝒜 : ∀ C, IsHardcoreSeparated R C → C ∈ 𝒜)
    {F : Set (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hF : Measurable (fun μ ↦ F (maternTypeIThinning R (measureSupportPts μ)))) :
    let C := multiscaleDecayConst d lam (max R 0 + 1)
    evariance (fun ω ↦ F (maternTypeIThinning R (measureSupportPts (N ω)))) P ≤
      ∫⁻ ω, ∫⁻ l in Ioi (1 : ℝ), ∫⁻ x : EuclideanSpace ℝ (Fin d), (ennOscillationOn 𝒜
        (Metric.ball x l) F (maternTypeIThinning R (measureSupportPts (N ω)))) ^ 2 *
        ENNReal.ofReal (l ^ (-(d : ℝ)) * (C * Real.exp (-(l - 1) / C))) ∂volume ∂volume ∂P :=
  evariance_le_of_local_poisson hlam hp _ 𝒜 (max R 0 + 1)
    (fun _ ↦ h𝒜 _ (isHardcoreSeparated_maternTypeIThinning R _)) (maternTypeI_local_ball R) hF

/-- **Duerinckx–Gloria Proposition 3.3 (Matérn Type I centers, `SatisfiesMultiscaleVariance`)**. -/
theorem maternTypeI_satisfiesMultiscaleVariance {d : ℕ} (lam : ℝ≥0) (R : ℝ)
    (𝒜 : Set (Set (EuclideanSpace ℝ (Fin d)))) (h𝒜 : ∀ C, IsHardcoreSeparated R C → C ∈ 𝒜) :
    let C := multiscaleDecayConst d lam (max R 0 + 1)
    SatisfiesMultiscaleVariance ((lam • (volume : Measure (EuclideanSpace ℝ (Fin d)))).poissonLaw)
      (fun μ ↦ maternTypeIThinning R (measureSupportPts μ)) 𝒜 (fun r ↦ C * Real.exp (-r / C)) :=
  satisfiesMultiscaleVariance_poissonLaw_of_local lam _ 𝒜 (max R 0 + 1)
    (fun _ ↦ h𝒜 _ (isHardcoreSeparated_maternTypeIThinning R _)) (maternTypeI_local_ball R)

/-- **Duerinckx–Gloria Proposition 3.3 (Matérn Type I germ-grain, `evariance` form)**. -/
theorem maternTypeI_germGrain_evariance_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin d))} {lam : ℝ} (hlam : 0 ≤ lam)
    (hp : IsPoissonRandomMeasure P N (ENNReal.ofReal lam • (volume : Measure _))) (R : ℝ)
    {O : Set (EuclideanSpace ℝ (Fin d))} {r : ℝ} (hO : O ⊆ Metric.closedBall 0 r)
    (𝒜 : Set (Set (EuclideanSpace ℝ (Fin d))))
    (h𝒜 : ∀ C, IsHardcoreSeparated R C → germGrainUnion O C ∈ 𝒜)
    {F : Set (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hF : Measurable (fun μ ↦ F (germGrainUnion O (maternTypeIThinning R (measureSupportPts μ))))) :
    let C := multiscaleDecayConst d lam (max R 0 + r + 1)
    evariance (fun ω ↦ F (germGrainUnion O (maternTypeIThinning R (measureSupportPts (N ω))))) P ≤
      ∫⁻ ω, ∫⁻ l in Ioi (1 : ℝ), ∫⁻ x : EuclideanSpace ℝ (Fin d), (ennOscillationOn 𝒜
        (Metric.ball x l) F (germGrainUnion O (maternTypeIThinning R (measureSupportPts (N ω)))))
        ^ 2 * ENNReal.ofReal (l ^ (-(d : ℝ)) * (C * Real.exp (-(l - 1) / C)))
        ∂volume ∂volume ∂P :=
  evariance_le_of_local_poisson hlam hp _ 𝒜 (max R 0 + r + 1)
    (fun _ ↦ h𝒜 _ (isHardcoreSeparated_maternTypeIThinning R _))
    (maternTypeI_germGrain_local_ball R hO) hF

/-- **Duerinckx–Gloria Proposition 3.3 (Matérn Type I germ-grain)**. -/
theorem maternTypeI_germGrain_satisfiesMultiscaleVariance {d : ℕ} (lam : ℝ≥0) (R : ℝ)
    {O : Set (EuclideanSpace ℝ (Fin d))} {r : ℝ} (hO : O ⊆ Metric.closedBall 0 r)
    (𝒜 : Set (Set (EuclideanSpace ℝ (Fin d))))
    (h𝒜 : ∀ C, IsHardcoreSeparated R C → germGrainUnion O C ∈ 𝒜) :
    let C := multiscaleDecayConst d lam (max R 0 + r + 1)
    SatisfiesMultiscaleVariance ((lam • (volume : Measure (EuclideanSpace ℝ (Fin d)))).poissonLaw)
      (fun μ ↦ germGrainUnion O (maternTypeIThinning R (measureSupportPts μ))) 𝒜
      (fun r' ↦ C * Real.exp (-r' / C)) :=
  satisfiesMultiscaleVariance_poissonLaw_of_local lam _ 𝒜 (max R 0 + r + 1)
    (fun _ ↦ h𝒜 _ (isHardcoreSeparated_maternTypeIThinning R _))
    (maternTypeI_germGrain_local_ball R hO)

/-- **Duerinckx–Gloria Proposition 3.3 (Matérn Type II centers, `evariance` form)**. -/
theorem maternTypeII_evariance_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)} {lam : ℝ} (hlam : 0 ≤ lam)
    {μ_mark : Measure ℝ} [IsProbabilityMeasure μ_mark]
    (hp : IsPoissonRandomMeasure P N ((ENNReal.ofReal lam • (volume : Measure _)).prod μ_mark))
    (R : ℝ) (𝒜 : Set (Set (EuclideanSpace ℝ (Fin d)))) (h𝒜 : ∀ C, IsHardcoreSeparated R C → C ∈ 𝒜)
    {F : Set (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hF : Measurable (fun μ ↦ F (maternTypeIIThinning R (measureSupportPts μ)))) :
    let C := multiscaleDecayConst d lam (max R 0 + 1)
    evariance (fun ω ↦ F (maternTypeIIThinning R (measureSupportPts (N ω)))) P ≤
      ∫⁻ ω, ∫⁻ l in Ioi (1 : ℝ), ∫⁻ x : EuclideanSpace ℝ (Fin d), (ennOscillationOn 𝒜
        (Metric.ball x l) F (maternTypeIIThinning R (measureSupportPts (N ω)))) ^ 2 *
        ENNReal.ofReal (l ^ (-(d : ℝ)) * (C * Real.exp (-(l - 1) / C))) ∂volume ∂volume ∂P :=
  evariance_le_of_local_marked_poisson hlam hp _ 𝒜 (max R 0 + 1)
    (fun _ ↦ h𝒜 _ (isHardcoreSeparated_maternTypeIIThinning R _)) (maternTypeII_local_ball R) hF

/-- **Duerinckx–Gloria Proposition 3.3 (Matérn Type II centers)**. -/
theorem maternTypeII_satisfiesMultiscaleVariance {d : ℕ} (lam : ℝ≥0) {μ_mark : Measure ℝ}
    [IsProbabilityMeasure μ_mark] (R : ℝ) (𝒜 : Set (Set (EuclideanSpace ℝ (Fin d))))
    (h𝒜 : ∀ C, IsHardcoreSeparated R C → C ∈ 𝒜) :
    let C := multiscaleDecayConst d lam (max R 0 + 1)
    SatisfiesMultiscaleVariance
      (((lam • (volume : Measure (EuclideanSpace ℝ (Fin d)))).prod μ_mark).poissonLaw)
      (fun μ ↦ maternTypeIIThinning R (measureSupportPts μ)) 𝒜 (fun r ↦ C * Real.exp (-r / C)) :=
  satisfiesMultiscaleVariance_poissonLaw_of_local_marked lam _ 𝒜 (max R 0 + 1)
    (fun _ ↦ h𝒜 _ (isHardcoreSeparated_maternTypeIIThinning R _)) (maternTypeII_local_ball R)

/-- **Duerinckx–Gloria Proposition 3.3 (Matérn Type II germ-grain, `evariance` form)**. -/
theorem maternTypeII_germGrain_evariance_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)} {lam : ℝ} (hlam : 0 ≤ lam)
    {μ_mark : Measure ℝ} [IsProbabilityMeasure μ_mark]
    (hp : IsPoissonRandomMeasure P N ((ENNReal.ofReal lam • (volume : Measure _)).prod μ_mark))
    (R : ℝ) {O : Set (EuclideanSpace ℝ (Fin d))} {r : ℝ} (hO : O ⊆ Metric.closedBall 0 r)
    (𝒜 : Set (Set (EuclideanSpace ℝ (Fin d))))
    (h𝒜 : ∀ C, IsHardcoreSeparated R C → germGrainUnion O C ∈ 𝒜)
    {F : Set (EuclideanSpace ℝ (Fin d)) → ℝ} (hF : Measurable
      (fun μ ↦ F (germGrainUnion O (maternTypeIIThinning R (measureSupportPts μ))))) :
    let C := multiscaleDecayConst d lam (max R 0 + r + 1)
    evariance (fun ω ↦ F (germGrainUnion O (maternTypeIIThinning R (measureSupportPts (N ω))))) P ≤
      ∫⁻ ω, ∫⁻ l in Ioi (1 : ℝ), ∫⁻ x : EuclideanSpace ℝ (Fin d), (ennOscillationOn 𝒜
        (Metric.ball x l) F (germGrainUnion O (maternTypeIIThinning R (measureSupportPts (N ω)))))
        ^ 2 * ENNReal.ofReal (l ^ (-(d : ℝ)) * (C * Real.exp (-(l - 1) / C)))
        ∂volume ∂volume ∂P :=
  evariance_le_of_local_marked_poisson hlam hp _ 𝒜 (max R 0 + r + 1)
    (fun _ ↦ h𝒜 _ (isHardcoreSeparated_maternTypeIIThinning R _))
    (maternTypeII_germGrain_local_ball R hO) hF

/-- **Duerinckx–Gloria Proposition 3.3 (Matérn Type II germ-grain)**. -/
theorem maternTypeII_germGrain_satisfiesMultiscaleVariance {d : ℕ} (lam : ℝ≥0) {μ_mark : Measure ℝ}
    [IsProbabilityMeasure μ_mark] (R : ℝ) {O : Set (EuclideanSpace ℝ (Fin d))} {r : ℝ}
    (hO : O ⊆ Metric.closedBall 0 r) (𝒜 : Set (Set (EuclideanSpace ℝ (Fin d))))
    (h𝒜 : ∀ C, IsHardcoreSeparated R C → germGrainUnion O C ∈ 𝒜) :
    let C := multiscaleDecayConst d lam (max R 0 + r + 1)
    SatisfiesMultiscaleVariance
      (((lam • (volume : Measure (EuclideanSpace ℝ (Fin d)))).prod μ_mark).poissonLaw)
      (fun μ ↦ germGrainUnion O (maternTypeIIThinning R (measureSupportPts μ))) 𝒜
      (fun r' ↦ C * Real.exp (-r' / C)) :=
  satisfiesMultiscaleVariance_poissonLaw_of_local_marked lam _ 𝒜 (max R 0 + r + 1)
    (fun _ ↦ h𝒜 _ (isHardcoreSeparated_maternTypeIIThinning R _))
    (maternTypeII_germGrain_local_ball R hO)

/-! ### Positive and negative witnesses -/

private lemma volume_ball_fin_one (x : EuclideanSpace ℝ (Fin 1)) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) = ENNReal.ofReal (2 * r) := by
  rw [EuclideanSpace.volume_ball (Fin 1) x r, Fintype.card_fin, pow_one, pow_one,
    show ((1 : ℕ) : ℝ) / 2 + 1 = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  have hpi : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  rw [show √Real.pi / (1 / 2 * √Real.pi) = 2 by field_simp [hpi.ne'],
    ← ENNReal.ofReal_mul hr, mul_comm r 2]

private lemma unitBall_evariance_lb :
    let E := EuclideanSpace ℝ (Fin 1); let P := (volume : Measure E).poissonLaw
    let X : Measure E → ℝ := fun μ ↦ if 1 ≤ μ (Metric.ball 0 1) then 1 else 0
    Measurable X ∧ ENNReal.ofReal (Real.exp (-2) * (1 / 4)) ≤ evariance X P := by
  intro E P X; classical
  have hA : MeasurableSet {μ : Measure E | 1 ≤ μ (Metric.ball 0 1)} :=
    measurableSet_le measurable_const (Measure.measurable_coe Metric.isOpen_ball.measurableSet)
  refine ⟨Measurable.ite hA measurable_const measurable_const, ?_⟩
  have hp := isPoissonRandomMeasure_poissonLaw (volume : Measure E); let := hp.isProbabilityMeasure
  have hvol : volume (Metric.ball (0 : E) 1) = 2 := by
    rw [volume_ball_fin_one 0 zero_le_one]; norm_num
  have hfin : volume (Metric.ball (0 : E) 1) < ∞ := by rw [hvol]; exact ENNReal.ofNat_lt_top
  let Z : Measure E → ℕ := fun μ ↦ ⌊(μ (Metric.ball 0 1)).toNNReal⌋₊
  have hZ_law : HasLaw Z (poissonMeasure 2) P := by
    simpa only [id_eq, hvol, ENNReal.toNNReal_ofNat]
      using hp.hasLaw_natFloor Metric.isOpen_ball.measurableSet hfin
  have hae_Z : ∀ᵐ μ ∂P, μ (Metric.ball 0 1) = (Z μ : ℝ≥0∞) := by
    simpa only [id_eq, Z] using
      (hp.ae_natCast_natFloor_eq Metric.isOpen_ball.measurableSet hfin).mono fun _ h ↦ h.symm
  have hP0 : ENNReal.ofReal (Real.exp (-2)) ≤ P {μ | 1 ≤ μ (Metric.ball 0 1)}ᶜ := by
    have h0 : P {μ | Z μ = 0} = ENNReal.ofReal (Real.exp (-2)) := by
      rw [hZ_law.measure_eq (measurableSet_singleton 0),
        show ({x : ℕ | x = 0} : Set ℕ) = {0} from rfl, poissonMeasure_singleton]; simp
    exact h0 ▸ measure_mono_ae (hae_Z.mono fun μ hμ (hZ0 : Z μ = 0) ↦ by
      change ¬ 1 ≤ μ (Metric.ball 0 1); rw [hμ, hZ0, Nat.cast_zero]; norm_num)
  have hP1 : ENNReal.ofReal (Real.exp (-2)) ≤ P {μ | 1 ≤ μ (Metric.ball 0 1)} := by
    have h1 : P {μ | Z μ = 1} = ENNReal.ofReal (2 * Real.exp (-2)) := by
      rw [hZ_law.measure_eq (measurableSet_singleton 1),
        show ({x : ℕ | x = 1} : Set ℕ) = {1} from rfl, poissonMeasure_singleton,
        ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2)]; simp [mul_comm]
    refine (ENNReal.ofReal_le_ofReal
      (show Real.exp (-2) ≤ 2 * Real.exp (-2) by linarith [Real.exp_pos (-2)])).trans ?_
    rw [← h1]; exact measure_mono_ae (hae_Z.mono fun μ hμ (hZ1 : Z μ = 1) ↦ by
      change 1 ≤ μ (Metric.ball 0 1); rw [hμ, hZ1, Nat.cast_one])
  set m : ℝ := P[X]; rw [ENNReal.ofReal_mul (Real.exp_pos _).le, evariance]
  by_cases hm : m ≤ 1 / 2
  · refine (mul_le_mul_of_nonneg_right hP1 bot_le).trans ?_
    rw [mul_comm, ← setLIntegral_const {μ : Measure E | 1 ≤ μ (Metric.ball 0 1)}]
    refine (setLIntegral_mono' hA fun μ (hμ : 1 ≤ μ _) ↦ ?_).trans (setLIntegral_le_lintegral _ _)
    have hX : X μ = 1 := by dsimp only [X]; exact ite_eq_left_iff.mpr fun h ↦ (h hμ).elim
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), hX]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [le_abs_self (1 - m)])
  · refine (mul_le_mul_of_nonneg_right hP0 bot_le).trans ?_
    rw [mul_comm, ← setLIntegral_const {μ : Measure E | 1 ≤ μ (Metric.ball 0 1)}ᶜ]
    refine (setLIntegral_mono' hA.compl fun μ (hμ : ¬ 1 ≤ μ _) ↦ ?_).trans
      (setLIntegral_le_lintegral _ _)
    have hX : X μ = 0 := by dsimp only [X]; exact ite_eq_right_iff.mpr fun h ↦ (hμ h).elim
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), hX]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [neg_le_abs (0 - m)])

/-- **Positive witness** on `EuclideanSpace ℝ (Fin 1)`: all four Matérn Type I and Type II
multiscale variance inequalities hold under `lam = 1`, `R = 1`, `O = Metric.closedBall 0 (1 / 4)`,
and `μ_mark = volume.restrict (Icc 0 1)`. -/
theorem exists_maternTypeI_and_typeII_multiscaleVariance_real :
    let E := EuclideanSpace ℝ (Fin 1); let O : Set E := Metric.closedBall 0 (1 / 4 : ℝ)
    let μ_mark : Measure ℝ := (volume : Measure ℝ).restrict (Icc 0 1)
    let 𝒜C : Set (Set E) := {C | IsHardcoreSeparated 1 C}
    let C₁ := multiscaleDecayConst 1 1 2; let C₂ := multiscaleDecayConst 1 1 (9 / 4 : ℝ)
    IsProbabilityMeasure μ_mark ∧ 0 < C₁ ∧ 0 < C₂ ∧
    HasExpDecayWeight (fun r ↦ C₁ * Real.exp (-r / C₁)) ∧
    HasExpDecayWeight (fun r ↦ C₂ * Real.exp (-r / C₂)) ∧
    SatisfiesMultiscaleVariance (((1 : ℝ≥0) • (volume : Measure E)).poissonLaw)
      (fun μ ↦ maternTypeIThinning 1 (measureSupportPts μ)) 𝒜C (fun r ↦ C₁ * Real.exp (-r / C₁)) ∧
    SatisfiesMultiscaleVariance (((1 : ℝ≥0) • (volume : Measure E)).poissonLaw)
      (fun μ ↦ germGrainUnion O (maternTypeIThinning 1 (measureSupportPts μ))) Set.univ
      (fun r ↦ C₂ * Real.exp (-r / C₂)) ∧
    SatisfiesMultiscaleVariance ((((1 : ℝ≥0) • (volume : Measure E)).prod μ_mark).poissonLaw)
      (fun μ ↦ maternTypeIIThinning 1 (measureSupportPts μ)) 𝒜C (fun r ↦ C₁ * Real.exp (-r / C₁)) ∧
    SatisfiesMultiscaleVariance ((((1 : ℝ≥0) • (volume : Measure E)).prod μ_mark).poissonLaw)
      (fun μ ↦ germGrainUnion O (maternTypeIIThinning 1 (measureSupportPts μ))) Set.univ
      (fun r ↦ C₂ * Real.exp (-r / C₂)) ∧
    (0 : E) ∈ measureSupportPts (Measure.dirac (0 : E) +
      Measure.dirac (WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ)))) ∧
    WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 8 : ℝ)) ∈
      germGrainUnion O (maternTypeIThinning 1 (measureSupportPts (Measure.dirac (0 : E) +
        Measure.dirac (WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ)))))) := by
  intro E O μ_mark 𝒜C C₁ C₂
  have h1 : (max (1 : ℝ) 0 + 1 : ℝ) = 2 := by norm_num
  have h2 : (max (1 : ℝ) 0 + (1 / 4 : ℝ) + 1 : ℝ) = 9 / 4 := by norm_num
  have instMark : IsProbabilityMeasure μ_mark :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  refine ⟨instMark,
    multiscaleDecayConst_pos 1 1 2, multiscaleDecayConst_pos 1 1 (9 / 4),
    hasExpDecayWeight_multiscaleDecayConst 1 1 2,
    hasExpDecayWeight_multiscaleDecayConst 1 1 (9 / 4),
    by simpa only [NNReal.coe_one, h1] using
      maternTypeI_satisfiesMultiscaleVariance (1 : ℝ≥0) 1 𝒜C (fun _ h ↦ h),
    by simpa only [NNReal.coe_one, h2] using
      maternTypeI_germGrain_satisfiesMultiscaleVariance
        (1 : ℝ≥0) 1 (r := (1 / 4 : ℝ)) Subset.rfl Set.univ (fun _ _ ↦ trivial),
    by simpa only [NNReal.coe_one, h1] using
      @maternTypeII_satisfiesMultiscaleVariance 1 (1 : ℝ≥0) μ_mark instMark 1 𝒜C (fun _ h ↦ h),
    by simpa only [NNReal.coe_one, h2] using
      @maternTypeII_germGrain_satisfiesMultiscaleVariance 1 (1 : ℝ≥0) μ_mark instMark
        1 O (1 / 4 : ℝ) Subset.rfl Set.univ (fun _ _ ↦ trivial),
    by rw [measureSupportPts_add_dirac]; exact mem_insert_of_mem _ (by simp), ?_⟩
  refine (mem_germGrainUnion_iff O _ _).mpr
    ⟨0, ?_, WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 8 : ℝ)), ?_, by simp⟩
  · rw [mem_maternTypeIThinning_iff, measureSupportPts_add_dirac, measureSupportPts_dirac]
    refine ⟨mem_insert_of_mem _ rfl, fun y hy hy0 ↦ ?_⟩
    rcases hy with rfl | hy
    · rw [dist_zero_left, PiLp.norm_eq_of_L2]; simp
    · exact (hy0 hy).elim
  · simp only [O, Metric.mem_closedBall, dist_zero_right]; rw [PiLp.norm_eq_of_L2]; simp; norm_num

/-- **Negative witness (zero weight)**: the multiscale variance inequality fails for `π = 0`. -/
theorem not_satisfiesMultiscaleVariance_zero_weight :
    let E := EuclideanSpace ℝ (Fin 1); let P := (volume : Measure E).poissonLaw
    let S : Measure E → Set E := fun μ ↦ if 1 ≤ μ (Metric.ball 0 1) then {0} else ∅
    ¬ SatisfiesMultiscaleVariance P S Set.univ (0 : ℝ → ℝ) := by
  intro E P S hmsv
  classical
  rw [satisfiesMultiscaleVariance_iff] at hmsv
  obtain ⟨_, hlhs⟩ := unitBall_evariance_lb
  let F : Set E → ℝ := fun T ↦ if (0 : E) ∈ T then 1 else 0
  have hFS : (fun μ ↦ F (S μ)) = fun μ ↦ if 1 ≤ μ (Metric.ball 0 1) then (1 : ℝ) else 0 := by
    ext μ; dsimp only [F, S]; split_ifs <;> simp_all
  have hrhs := hmsv F (by change Measurable (fun μ ↦ F (S μ)); rwa [hFS])
  rw [hFS] at hrhs
  simp only [Pi.zero_apply, mul_zero, ENNReal.ofReal_zero, lintegral_const, zero_mul] at hrhs
  exact not_lt_of_ge hrhs ((ENNReal.ofReal_pos.mpr (by positivity)).trans_le hlhs)

/-- **Negative witness (failure without finite-range locality)**: toggling between `∅` and `{0, v}`
with `dist 0 v = 20` fails `SatisfiesMultiscaleVariance` for `r ↦ Real.exp (-r)`. -/
theorem not_satisfiesMultiscaleVariance_nonlocal_map :
    let E := EuclideanSpace ℝ (Fin 1); let P := (volume : Measure E).poissonLaw
    let v : E := WithLp.toLp 2 (fun _ : Fin 1 ↦ (20 : ℝ))
    let S : Measure E → Set E := fun μ ↦ if 1 ≤ μ (Metric.ball 0 1) then {0, v} else ∅
    let 𝒜 : Set (Set E) := {∅, {0, v}}; let π : ℝ → ℝ := fun r ↦ Real.exp (-r)
    HasExpDecayWeight π ∧ ¬ SatisfiesMultiscaleVariance P S 𝒜 π := by
  intro E P v S 𝒜 π; classical
  refine ⟨by simpa [π] using hasExpDecayWeight_exp_decay 1 zero_lt_one, fun hmsv ↦ ?_⟩
  rw [satisfiesMultiscaleVariance_iff] at hmsv; obtain ⟨_, hlhs_lb⟩ := unitBall_evariance_lb
  let F : Set E → ℝ := fun T ↦ if (0 : E) ∈ T then 1 else 0
  have hFS : (fun μ ↦ F (S μ)) = fun μ ↦ if 1 ≤ μ (Metric.ball 0 1) then (1 : ℝ) else 0 := by
    ext μ; dsimp only [F, S]; split_ifs <;> simp_all
  have hF_meas : Measurable (F ∘ S) := by change Measurable (fun μ ↦ F (S μ)); rwa [hFS]
  let := (isPoissonRandomMeasure_poissonLaw (volume : Measure E)).isProbabilityMeasure
  have hosc_le : ∀ μ (l : ℝ) (x : E), (ennOscillationOn 𝒜 (Metric.ball x l) F (S μ)) ^ 2 *
      ENNReal.ofReal (l ^ (-(1 : ℝ)) * π (l - 1)) ≤ (Ioi (10 : ℝ)).indicator (fun l ↦
      (Metric.ball (0 : E) l).indicator (fun _ ↦ ENNReal.ofReal
        (l ^ (-(1 : ℝ)) * Real.exp (-(l - 1)))) x) l := fun μ l x ↦ by
    by_cases hcond : l ∈ Ioi (10 : ℝ) ∧ x ∈ Metric.ball (0 : E) l
    · rw [indicator_of_mem hcond.1, indicator_of_mem hcond.2]
      have h1 : ennOscillationOn 𝒜 (Metric.ball x l) F (S μ) ≤ 1 := by
        rw [ennOscillationOn_def]; refine iSup₂_le fun _ _ ↦ iSup₂_le fun _ _ ↦
          ENNReal.ofReal_le_one.mpr (by dsimp only [F]; split_ifs <;> norm_num)
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left' h1 2) bot_le).trans_eq (by simp [π])
    · have h0 : ennOscillationOn 𝒜 (Metric.ball x l) F (S μ) = 0 := by
        have h_agree : ∀ {T}, T ∈ 𝒜 → AgreeOutside (Metric.ball x l) (S μ) T →
            ((0 : E) ∈ T ↔ (0 : E) ∈ S μ) := fun {T} hT hA ↦ by
          have hmem := agreeOutside_iff_forall_not_mem.mp hA
          by_cases h0i : (0 : E) ∈ Metric.ball x l
          · have hl10 : l ≤ 10 := by
              by_contra hlgt
              push Not at hlgt
              exact hcond ⟨hlgt, by simpa [Metric.mem_ball, dist_comm] using h0i⟩
            have hvi : v ∉ Metric.ball x l := fun hv ↦ by
              have hd : dist (0 : E) v = 20 := by rw [dist_zero_left, PiLp.norm_eq_of_L2]; simp [v]
              linarith [dist_triangle 0 x v, Metric.mem_ball.mp h0i,
                (by simpa [dist_comm] using Metric.mem_ball.mp hv : dist x v < l)]
            have h0v : ∀ A ∈ 𝒜, ((0 : E) ∈ A ↔ v ∈ A) := fun A hA ↦ by
              rcases hA with rfl | rfl <;> simp
            exact (h0v T hT).trans ((hmem v hvi).symm.trans
              (h0v (S μ) (by dsimp only [S, 𝒜]; split_ifs <;> simp)).symm)
          · exact (hmem 0 h0i).symm
        rw [ennOscillationOn_def]; refine iSup₂_eq_bot.mpr fun T₁ hT₁ ↦ iSup₂_eq_bot.mpr
          fun T₂ hT₂ ↦ ?_
        dsimp only [F]; simp [(h_agree hT₁.1 hT₁.2).trans (h_agree hT₂.1 hT₂.2).symm]
      simp [h0]
  have hrhs_ub : (∫⁻ ω, ∫⁻ l in Ioi (1 : ℝ), ∫⁻ x : E, (ennOscillationOn 𝒜 (Metric.ball x l) F
      (S ω)) ^ 2 * ENNReal.ofReal (l ^ (-(1 : ℝ)) * π (l - 1)) ∂volume ∂volume ∂P) ≤
      ENNReal.ofReal (2 * Real.exp (-9)) := by
    refine (lintegral_mono fun ω ↦ ?_).trans (by rw [lintegral_const, measure_univ, mul_one])
    refine (setLIntegral_mono' measurableSet_Ioi fun l _ ↦ lintegral_mono fun x ↦
      hosc_le ω l x).trans_eq ?_
    trans ∫⁻ l in Ioi (1 : ℝ), (Ioi (10 : ℝ)).indicator (fun l ↦
        ENNReal.ofReal (2 * Real.exp (-(l - 1)))) l ∂volume
    · refine setLIntegral_congr_fun measurableSet_Ioi fun l _ ↦ ?_
      by_cases hl10 : l ∈ Ioi (10 : ℝ)
      · have hl10' : 10 < l := hl10
        rw [indicator_of_mem hl10, lintegral_congr (fun x ↦ indicator_of_mem hl10 _),
          lintegral_indicator Metric.isOpen_ball.measurableSet, setLIntegral_const,
          volume_ball_fin_one 0 (by linarith), mul_comm, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; rw [Real.rpow_neg (by linarith), Real.rpow_one]
        field_simp [(by linarith : l ≠ 0)]
      · simp [indicator_of_notMem hl10]
    rw [← lintegral_indicator measurableSet_Ioi, indicator_indicator, inter_eq_right.mpr
      (Ioi_subset_Ioi (by norm_num)), lintegral_indicator measurableSet_Ioi]
    have heq : (fun l : ℝ ↦ 2 * Real.exp (-(l - 1))) = fun l ↦ (2 * Real.exp 1) * Real.exp (-l) :=
      funext fun l ↦ by rw [mul_assoc, ← Real.exp_add]; ring_nf
    have hint : IntegrableOn (fun l : ℝ ↦ 2 * Real.exp (-(l - 1))) (Ioi 10) volume := by
      rw [heq]; exact ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 10).congr_fun
        (fun _ _ ↦ by rw [neg_one_mul]) measurableSet_Ioi).const_mul (2 * Real.exp 1)
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ by positivity),
      heq, integral_const_mul, integral_exp_neg_Ioi 10, mul_assoc, ← Real.exp_add]; norm_num
  have h_contra : ENNReal.ofReal (Real.exp (-2) * (1 / 4)) ≤ ENNReal.ofReal (2 * Real.exp (-9)) :=
    ((by simpa [hFS] using hlhs_lb : ENNReal.ofReal (Real.exp (-2) * (1 / 4)) ≤
      evariance (fun ω ↦ F (S ω)) P).trans
      (by simpa only [Nat.cast_one] using hmsv F hF_meas)).trans hrhs_ub
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h_contra
  have hexp_gt : (8 : ℝ) < Real.exp 7 := by
    have he7 : (Real.exp 1) ^ 7 = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
    have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    linarith [pow_lt_pow_left₀ h2 (by norm_num) (by norm_num : 7 ≠ 0), he7,
      (by norm_num : (8 : ℝ) ≤ 2 ^ 7)]
  have hrew : Real.exp (-2) = Real.exp 7 * Real.exp (-9) := by rw [← Real.exp_add]; norm_num
  have hpos : 0 < Real.exp (-9) := Real.exp_pos (-9)
  rw [hrew] at h_contra; nlinarith

end ProbabilityTheory
