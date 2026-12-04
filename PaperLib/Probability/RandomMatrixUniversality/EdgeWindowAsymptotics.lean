module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeWignerTransfer
public import PaperLib.Probability.RandomMatrixUniversality.EdgeTraceExpansion

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Edge Window Scales, Rigidity Net Geometry, and Asymptotic Bounds

Under standard Lean axioms, deterministic `rpow` scales, rigidity-net geometry, edge-window
bounds, and asymptotic
vanishing of edge comparison error terms for `LocalSemicircleRigidity`, `LocalSemicircleEdge`, and
`EdgeGreenComparison`.

## Main definitions
* `ProbabilityTheory.rigidityEta` (`N^(-2/3 - 1/1600)`)
* `ProbabilityTheory.rigidityCutoff` (`2 + (1 / 2) * N^(-2/3 + 1/200)`)
* `ProbabilityTheory.edgeUpperEta` (`N^(-2/3 + 1/120)`)
* `ProbabilityTheory.edgeCmpEta` (`N^(-2/3 - 1/40)`)
* `ProbabilityTheory.edgeWindowCutoff` (`2 + N^(-2/3 + 1/200)`)
* `ProbabilityTheory.edgeDeltaG` (`100 * N^(-1/3 + 3/80)`)
* `ProbabilityTheory.rigidityNetCount`

## Main theorems
* `ProbabilityTheory.rigidityNet_cover`
* `ProbabilityTheory.edgeUpper_window_bounds`
* `ProbabilityTheory.eventually_edgeSandwichParams`
* `ProbabilityTheory.eventually_edgeSandwich_htail`
* `ProbabilityTheory.tendsto_edgeComparisonErr_zero`
-/

public section
noncomputable section

open Complex Filter MeasureTheory Set Topology TauCeti.Probability
open scoped NNReal

namespace ProbabilityTheory

/-! ### Part 1: Canonical Edge & Rigidity Scales -/
section CanonicalScales

/-- Rigidity net imaginary scale `η_C(N) = N^(-2/3 - 1/1600)`. -/
def rigidityEta (N : ℕ) : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3 - 1 / 1600)

/-- Rigidity spectral cutoff `2 + (1 / 2) * N^(-2/3 + 1/200)`. -/
def rigidityCutoff (N : ℕ) : ℝ := 2 + (1 / 2 : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 200)

/-- Upper-level edge local-law scale `η_edge(N) = N^(-2/3 + 1/120)`. -/
def edgeUpperEta (N : ℕ) : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 120)

/-- Comparison imaginary scale `η_cmp(N) = N^(-2/3 - 1/40)`. -/
def edgeCmpEta (N : ℕ) : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3 - 1 / 40)

/-- Upper edge window spectral cutoff `E₂(N) = 2 + N^(-2/3 + 1/200)`. -/
def edgeWindowCutoff (N : ℕ) : ℝ := 2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 200)

/-- Target edge resolvent error `δ_G(N) = 100 * N^(-1/3 + 3/80)`. -/
def edgeDeltaG (N : ℕ) : ℝ := 100 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 3 / 80)

/-- Number of steps in the rigidity net covering `[rigidityCutoff N, 300 * N^(1/200)]`. -/
def rigidityNetCount (N : ℕ) : ℕ :=
  Nat.ceil ((300 * (N : ℝ) ^ (1 / 200 : ℝ) - rigidityCutoff N) / (2 * rigidityEta N))

/-- Definitional expansion of `rigidityEta`. -/
theorem rigidityEta_def (N : ℕ) :
    rigidityEta N = (N : ℝ) ^ (-(2 : ℝ) / 3 - 1 / 1600) := by rfl

/-- Definitional expansion of `rigidityCutoff`. -/
theorem rigidityCutoff_def (N : ℕ) :
    rigidityCutoff N = 2 + (1 / 2 : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 200) := by rfl

/-- Definitional expansion of `edgeUpperEta`. -/
theorem edgeUpperEta_def (N : ℕ) :
    edgeUpperEta N = (N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 120) := by rfl

/-- Definitional expansion of `edgeCmpEta`. -/
theorem edgeCmpEta_def (N : ℕ) :
    edgeCmpEta N = (N : ℝ) ^ (-(2 : ℝ) / 3 - 1 / 40) := by rfl

/-- Definitional expansion of `edgeWindowCutoff`. -/
theorem edgeWindowCutoff_def (N : ℕ) :
    edgeWindowCutoff N = 2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 200) := by rfl

/-- Definitional expansion of `edgeDeltaG`. -/
theorem edgeDeltaG_def (N : ℕ) :
    edgeDeltaG N = 100 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 3 / 80) := by rfl

/-- Definitional expansion of `rigidityNetCount`. -/
theorem rigidityNetCount_def (N : ℕ) :
    rigidityNetCount N =
      Nat.ceil ((300 * (N : ℝ) ^ (1 / 200 : ℝ) - rigidityCutoff N) /
        (2 * rigidityEta N)) := by rfl

/-- Value of `rigidityEta` at `N = 1`. -/
@[simp] theorem rigidityEta_one : rigidityEta 1 = 1 := by simp [rigidityEta]

/-- Value of `edgeUpperEta` at `N = 1`. -/
@[simp] theorem edgeUpperEta_one : edgeUpperEta 1 = 1 := by simp [edgeUpperEta]

/-- Value of `edgeCmpEta` at `N = 1`. -/
@[simp] theorem edgeCmpEta_one : edgeCmpEta 1 = 1 := by simp [edgeCmpEta]

/-- Value of `edgeDeltaG` at `N = 1`. -/
@[simp] theorem edgeDeltaG_one : edgeDeltaG 1 = 100 := by simp [edgeDeltaG]

/-- Positivity of `rigidityEta N` for `1 ≤ N`. -/
theorem rigidityEta_pos {N : ℕ} (hN : 1 ≤ N) : 0 < rigidityEta N :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _

/-- Positivity of `edgeUpperEta N` for `1 ≤ N`. -/
theorem edgeUpperEta_pos {N : ℕ} (hN : 1 ≤ N) : 0 < edgeUpperEta N :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _

/-- Positivity of `edgeCmpEta N` for `1 ≤ N`. -/
theorem edgeCmpEta_pos {N : ℕ} (hN : 1 ≤ N) : 0 < edgeCmpEta N :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _

/-- Positivity of `edgeDeltaG N` for `1 ≤ N`. -/
theorem edgeDeltaG_pos {N : ℕ} (hN : 1 ≤ N) : 0 < edgeDeltaG N :=
  mul_pos (by norm_num) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _)

end CanonicalScales

/-! ### Private `rpow` Asymptotic Helpers -/
section RpowHelpers

private lemma exists_nat_rpow_ge_const {C α : ℝ} (hα : 0 < α) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → C ≤ (N : ℝ) ^ α := by
  have ht : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (ht.eventually_ge_atTop C)
  exact ⟨max 1 N₁, le_max_left _ _, fun N hN ↦ hN₁ N ((le_max_right _ _).trans hN)⟩

private lemma exists_nat_const_mul_rpow_le {C c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → C * (N : ℝ) ^ (-α) ≤ c := by
  obtain ⟨N₀, hN₀, hbd⟩ := exists_nat_rpow_ge_const (C := max C 0 / c) hα
  refine ⟨N₀, hN₀, fun N hN ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (hN₀.trans hN)
  have hpow : 0 < (N : ℝ) ^ α := Real.rpow_pos_of_pos hNpos α
  have hC : C ≤ max C 0 := le_max_left _ _
  have hdiv : max C 0 ≤ c * (N : ℝ) ^ α := by
    have := (div_le_iff₀ hc).mp (hbd N hN); linarith
  rw [Real.rpow_neg hNpos.le]
  calc C * ((N : ℝ) ^ α)⁻¹
      ≤ max C 0 * ((N : ℝ) ^ α)⁻¹ := mul_le_mul_of_nonneg_right hC (by positivity)
    _ ≤ (c * (N : ℝ) ^ α) * ((N : ℝ) ^ α)⁻¹ :=
        mul_le_mul_of_nonneg_right hdiv (by positivity)
    _ = c := by field_simp [hpow.ne']

private lemma sqrt_rpow_nat {N : ℕ} (hN : 1 ≤ N) (α : ℝ) :
    Real.sqrt ((N : ℝ) ^ α) = (N : ℝ) ^ (α / 2) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]
  congr 1; ring

private lemma rpow_le_one_of_nonpos {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : α ≤ 0) :
    (N : ℝ) ^ α ≤ 1 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  calc (N : ℝ) ^ α ≤ (N : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hα
    _ = 1 := Real.rpow_zero _

private lemma one_le_rpow_of_nonneg {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 ≤ α) :
    1 ≤ (N : ℝ) ^ α := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  calc (1 : ℝ) = (N : ℝ) ^ (0 : ℝ) := (Real.rpow_zero _).symm
    _ ≤ (N : ℝ) ^ α := Real.rpow_le_rpow_of_exponent_le hN1 hα

private lemma rpow_mul_rpow_nat {N : ℕ} (hN : 1 ≤ N) (a b : ℝ) :
    (N : ℝ) ^ a * (N : ℝ) ^ b = (N : ℝ) ^ (a + b) :=
  (Real.rpow_add (Nat.cast_pos.mpr hN) a b).symm

private lemma rpow_div_rpow_nat {N : ℕ} (hN : 1 ≤ N) (a b : ℝ) :
    (N : ℝ) ^ a / (N : ℝ) ^ b = (N : ℝ) ^ (a - b) :=
  (Real.rpow_sub (Nat.cast_pos.mpr hN) a b).symm

private lemma mul_rpow_nat {N : ℕ} (hN : 1 ≤ N) (a : ℝ) :
    (N : ℝ) * (N : ℝ) ^ a = (N : ℝ) ^ (1 + a) := by
  simpa only [Real.rpow_one] using rpow_mul_rpow_nat hN 1 a

private lemma norm_stabilityDenom_le_add_one {E η : ℝ} (hE : 2 ≤ E)
    (hη : 0 < η) (hη1 : η ≤ 1) :
    ‖semicircleStabilityDenom 0 1 ((E : ℂ) + Complex.I * (η : ℂ))‖ ≤ E + 1 := by
  set z : ℂ := (E : ℂ) + Complex.I * (η : ℂ)
  have hz : 0 < z.im := by simp [z, hη]
  have hsq : ‖semicircleStabilityDenom 0 1 z‖ ^ 2 = ‖z - 2‖ * ‖z + 2‖ := by
    rw [← norm_pow, semicircleStabilityDenom_sq (a := 0) (v := 1) hz, ← norm_mul]
    congr 1; simp; ring
  have h1 : ‖z - 2‖ ≤ E - 1 := by
    have heq : z - 2 = ((E - 2 : ℝ) : ℂ) + Complex.I * (η : ℂ) := by
      simp only [z]; push_cast; ring
    rw [heq]
    have htri := norm_add_le ((E - 2 : ℝ) : ℂ) (Complex.I * (η : ℂ))
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith),
      norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hη.le] at htri
    linarith
  have h2 : ‖z + 2‖ ≤ E + 3 := by
    have heq : z + 2 = ((E + 2 : ℝ) : ℂ) + Complex.I * (η : ℂ) := by
      simp only [z]; push_cast; ring
    rw [heq]
    have htri := norm_add_le ((E + 2 : ℝ) : ℂ) (Complex.I * (η : ℂ))
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith),
      norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hη.le] at htri
    linarith
  have hprod : ‖semicircleStabilityDenom 0 1 z‖ ^ 2 ≤ (E + 1) ^ 2 := by
    rw [hsq]
    have hmul := mul_le_mul h1 h2 (norm_nonneg _) (by linarith)
    nlinarith
  nlinarith [norm_nonneg (semicircleStabilityDenom 0 1 z)]

end RpowHelpers

/-! ### Part 2: Rigidity Net Geometry -/
section RigidityNet

private lemma rigidityNet_geom {N : ℕ} (hN : 1 ≤ N) :
    rigidityCutoff N ≤ 300 * (N : ℝ) ^ (1 / 200 : ℝ) ∧
    300 * (N : ℝ) ^ (1 / 200 : ℝ) ≤
      rigidityCutoff N + 2 * (rigidityNetCount N : ℝ) * rigidityEta N ∧
    rigidityNetCount N ≤ 300 * N ∧
    ∀ j : Fin (rigidityNetCount N + 1),
      rigidityCutoff N + (2 * (j : ℝ) + 1) * rigidityEta N ∈
        Set.Icc (rigidityCutoff N) (310 * (N : ℝ) ^ (1 / 200 : ℝ)) := by
  have hN1_real : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hη_pos : 0 < rigidityEta N := rigidityEta_pos hN
  have hη_le1 : rigidityEta N ≤ 1 := rpow_le_one_of_nonpos hN (by norm_num)
  have hN200_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 200 : ℝ) :=
    one_le_rpow_of_nonneg hN (by norm_num)
  have hcut_le : rigidityCutoff N ≤ 300 * (N : ℝ) ^ (1 / 200 : ℝ) := by
    have hpow : (N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 200) ≤ 1 :=
      rpow_le_one_of_nonpos hN (by norm_num)
    rw [rigidityCutoff_def]; linarith
  have hcover : 300 * (N : ℝ) ^ (1 / 200 : ℝ) ≤
      rigidityCutoff N + 2 * (rigidityNetCount N : ℝ) * rigidityEta N := by
    have hceil := Nat.le_ceil
      ((300 * (N : ℝ) ^ (1 / 200 : ℝ) - rigidityCutoff N) / (2 * rigidityEta N))
    have hmul := mul_le_mul_of_nonneg_right hceil (by positivity : 0 ≤ 2 * rigidityEta N)
    rw [div_mul_cancel₀ _ (by positivity)] at hmul
    rw [rigidityNetCount_def]; linarith
  have hM_le : rigidityNetCount N ≤ 300 * N := by
    have hdiv : (300 * (N : ℝ) ^ (1 / 200 : ℝ) - rigidityCutoff N) / (2 * rigidityEta N) ≤
        150 * (N : ℝ) := by
      have hcut_nn : 0 ≤ rigidityCutoff N := by rw [rigidityCutoff_def]; positivity
      calc (300 * (N : ℝ) ^ (1 / 200 : ℝ) - rigidityCutoff N) / (2 * rigidityEta N)
          ≤ (300 * (N : ℝ) ^ (1 / 200 : ℝ)) / (2 * rigidityEta N) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = 150 * ((N : ℝ) ^ (1 / 200 : ℝ) / (N : ℝ) ^ (-(2 : ℝ) / 3 - 1 / 1600)) := by
            rw [rigidityEta_def]; ring
        _ = 150 * (N : ℝ) ^ ((1 / 200 : ℝ) - (-(2 : ℝ) / 3 - 1 / 1600)) := by
            rw [rpow_div_rpow_nat hN]
        _ ≤ 150 * (N : ℝ) ^ (1 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hN1_real (by norm_num)) (by norm_num)
        _ = 150 * (N : ℝ) := by rw [Real.rpow_one]
    have hlt : rigidityNetCount N ≤ 150 * N := by
      rw [rigidityNetCount_def, Nat.ceil_le]
      simpa [Nat.cast_mul] using hdiv
    omega
  have hnet_mem : ∀ j : Fin (rigidityNetCount N + 1),
      rigidityCutoff N + (2 * (j : ℝ) + 1) * rigidityEta N ∈
        Set.Icc (rigidityCutoff N) (310 * (N : ℝ) ^ (1 / 200 : ℝ)) := fun j ↦ by
    refine ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) j.val], ?_⟩
    have hj_le : (j : ℝ) ≤ (rigidityNetCount N : ℝ) := by
      exact_mod_cast Nat.lt_succ_iff.mp j.isLt
    have hM_lt : (rigidityNetCount N : ℝ) <
        (300 * (N : ℝ) ^ (1 / 200 : ℝ) - rigidityCutoff N) / (2 * rigidityEta N) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (by linarith) (by positivity))
    have hmul : 2 * (rigidityNetCount N : ℝ) * rigidityEta N ≤
        300 * (N : ℝ) ^ (1 / 200 : ℝ) - rigidityCutoff N + 2 * rigidityEta N := by
      have h := mul_le_mul_of_nonneg_right hM_lt.le (by positivity : 0 ≤ 2 * rigidityEta N)
      rw [add_mul, div_mul_cancel₀ _ (by positivity)] at h
      linarith
    nlinarith
  exact ⟨hcut_le, hcover, hM_le, hnet_mem⟩

private lemma rigidityNet_point_bounds {N : ℕ} (hNge1 : 1 ≤ N)
    (h1 : 8 * (N : ℝ) ^ (-(3 / 800 : ℝ)) ≤ 1)
    (h2 : 311 * (N : ℝ) ^ (-(1 / 3 - 1 / 400 - 1 / 200 : ℝ)) ≤ 1)
    (h3 : 2 * (N : ℝ) ^ (-(1 / 4000 : ℝ)) ≤ 1)
    (h4 : (7 : ℝ) ≤ (N : ℝ) ^ (3 / 1600 : ℝ))
    (h5 : 1500 * (N : ℝ) ^ (-(3 / 20000 : ℝ)) ≤ 1 / 32)
    (h6 : 27500 * (N : ℝ) ^ (-(1 / 3 + 5 / 1600 - 1 / 10000 : ℝ)) ≤ 1 / 32)
    {E : ℝ} (hE : E ∈ Set.Icc (rigidityCutoff N) (310 * (N : ℝ) ^ (1 / 200 : ℝ))) :
    let z : ℂ := (E : ℂ) + Complex.I * (rigidityEta N : ℂ)
    let β : ℝ := ‖semicircleStabilityDenom 0 1 z‖
    let B : ℝ := max 1 β
    1 ≤ E ∧ E ≤ 310 * (N : ℝ) ^ (1 / 200 : ℝ) ∧
    rigidityEta N ≤ max 10 (4 * E) ∧
    (N : ℝ) ^ (3 / 1600 : ℝ) ≤ (N : ℝ) * rigidityEta N * β ∧
    (resolventTransform (semicircleReal 0 1) z).im ≤
      (1 / 8) * ((N : ℝ) * rigidityEta N)⁻¹ ∧
    rigidityEta N ≤ (N : ℝ) ^ (-(1 : ℝ) / 1000) * β ∧
    2 * (resolventTransform (semicircleReal 0 1) z).im +
        (N : ℝ) ^ (1 / 1600 : ℝ) * B ^ 2 / ((N : ℝ) * rigidityEta N) +
        (N : ℝ) ^ (1 / 1600 : ℝ) * B / Real.sqrt N ≤
      2 * (N : ℝ) ^ (-(1 : ℝ) / 1000) * β ∧
    7 / ((N : ℝ) * rigidityEta N) ≤ β ∧
    (N : ℝ) ^ (1 / 10000 : ℝ) *
        (1500 * Real.sqrt (Real.sqrt ((N : ℝ) ^ (-(1 : ℝ) / 1000))) +
          2500 * ((11 * B) * rigidityEta N / β)) ≤ 1 / 16 := by
  intro z β B
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hNge1
  have hN1_real : (1 : ℝ) ≤ N := by exact_mod_cast hNge1
  have hη_pos : 0 < rigidityEta N := rigidityEta_pos hNge1
  have hη_le1 : rigidityEta N ≤ 1 := rpow_le_one_of_nonpos hNge1 (by norm_num)
  have hN200_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 200 : ℝ) :=
    one_le_rpow_of_nonneg hNge1 (by norm_num)
  have hE2_ge : (1 / 2 : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 200) ≤ E - 2 := by
    have := hE.1; rw [rigidityCutoff_def] at this; linarith
  have hE_gt2 : 2 < E := by
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 200) := by positivity
    linarith
  have hsqrt_E2 : (1 / 2 : ℝ) * Real.sqrt 2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 400) ≤
      Real.sqrt (E - 2) := by
    have hsq_pow : ((N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 400)) ^ 2 =
        (N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 200) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; norm_num
    have heq : (1 / 2 : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 200) =
        ((1 / 2 : ℝ) * Real.sqrt 2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 400)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), hsq_pow]; ring
    rw [heq] at hE2_ge
    exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hE2_ge)
  have hsqrt2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    have h : (1 : ℝ) ^ 2 ≤ 2 := by norm_num
    exact (Real.sqrt_sq (by norm_num)).symm.trans_le (Real.sqrt_le_sqrt h)
  have hβ_ge : (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 400) ≤ β := by
    have hmax := norm_stabilityDenom_ge_two_sqrt_max (E := E) (η := rigidityEta N)
      hE_gt2.le hη_pos
    have hle : Real.sqrt (E - 2) ≤ Real.sqrt (max (E - 2) (rigidityEta N)) :=
      Real.sqrt_le_sqrt (le_max_left _ _)
    have hstep : Real.sqrt 2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 400) ≤ 2 * Real.sqrt (E - 2) := by
      linarith
    have hβ_sqrt := hstep.trans ((mul_le_mul_of_nonneg_left hle (by norm_num)).trans hmax)
    exact (le_mul_of_one_le_left (by positivity) hsqrt2_ge1).trans hβ_sqrt
  have hβ_pos : 0 < β := lt_of_lt_of_le (by positivity) hβ_ge
  have hNη_eq : (N : ℝ) * rigidityEta N = (N : ℝ) ^ ((1 : ℝ) / 3 - 1 / 1600) := by
    rw [rigidityEta_def, mul_rpow_nat hNge1]; congr 1; ring
  have hprod_ge : (N : ℝ) ^ (3 / 1600 : ℝ) ≤ (N : ℝ) * rigidityEta N * β := by
    rw [hNη_eq]
    calc (N : ℝ) ^ (3 / 1600 : ℝ)
        = (N : ℝ) ^ ((1 : ℝ) / 3 - 1 / 1600) * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 400) := by
          rw [rpow_mul_rpow_nat hNge1]; congr 1; ring
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 3 - 1 / 1600) * β :=
          mul_le_mul_of_nonneg_left hβ_ge (by positivity)
  have hβ_le : β ≤ 311 * (N : ℝ) ^ (1 / 200 : ℝ) :=
    (norm_stabilityDenom_le_add_one hE_gt2.le hη_pos hη_le1).trans (by linarith [hE.2])
  have hinv_β : β⁻¹ ≤ (N : ℝ) ^ ((1 : ℝ) / 3 - 1 / 400) := by
    rw [show (N : ℝ) ^ ((1 : ℝ) / 3 - 1 / 400) = ((N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 400))⁻¹ by
      rw [← Real.rpow_neg hNpos.le]; congr 1; ring]
    exact inv_anti₀ (by positivity) hβ_ge
  have hB_div_β : B / β ≤ (N : ℝ) ^ ((1 : ℝ) / 3 - 1 / 400) := by
    by_cases hβ1 : β ≤ 1
    · rw [show B = 1 from max_eq_left hβ1, one_div]; exact hinv_β
    · rw [show B = β from max_eq_right (le_of_not_ge hβ1), div_self hβ_pos.ne']
      exact one_le_rpow_of_nonneg hNge1 (by norm_num)
  have hB2_div_β : B ^ 2 / β ≤ (N : ℝ) ^ ((1 : ℝ) / 3 - 1 / 400) := by
    by_cases hβ1 : β ≤ 1
    · rw [show B = 1 from max_eq_left hβ1, one_pow, one_div]; exact hinv_β
    · rw [show B = β from max_eq_right (le_of_not_ge hβ1), sq, mul_div_cancel_right₀ _ hβ_pos.ne']
      have hpow_mul := mul_le_mul_of_nonneg_right h2
        (Real.rpow_pos_of_pos hNpos ((1 : ℝ) / 3 - 1 / 400)).le
      rw [one_mul, mul_assoc, rpow_mul_rpow_nat hNge1] at hpow_mul
      have hexp : -(1 / 3 - 1 / 400 - 1 / 200 : ℝ) + ((1 : ℝ) / 3 - 1 / 400) = 1 / 200 := by ring
      rw [hexp] at hpow_mul
      exact hβ_le.trans hpow_mul
  have him_le : (resolventTransform (semicircleReal 0 1) z).im ≤
      (1 / 8) * ((N : ℝ) * rigidityEta N)⁻¹ := by
    have hsc := im_semicircle_le_div_two_sqrt hE_gt2 hη_pos
    have hden_ge : (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 400) ≤ 2 * Real.sqrt (E - 2) :=
      (le_mul_of_one_le_left (by positivity) hsqrt2_ge1).trans (by linarith)
    have him1 : (resolventTransform (semicircleReal 0 1) z).im ≤
        rigidityEta N / (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 400) :=
      hsc.trans (div_le_div_of_nonneg_left hη_pos.le (by positivity) hden_ge)
    have hmul : 8 * ((N : ℝ) * rigidityEta N) *
        (rigidityEta N / (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 400)) ≤ 1 := by
      rw [hNη_eq, rigidityEta_def, rpow_div_rpow_nat hNge1, mul_assoc, rpow_mul_rpow_nat hNge1]
      have hexp : ((1 : ℝ) / 3 - 1 / 1600) +
          ((-(2 : ℝ) / 3 - 1 / 1600) - (-(1 : ℝ) / 3 + 1 / 400)) = -(3 / 800 : ℝ) := by ring
      rw [hexp]; exact h1
    have hNη_pos : 0 < (N : ℝ) * rigidityEta N := by positivity
    have hrew : (1 / 8 : ℝ) * ((N : ℝ) * rigidityEta N)⁻¹ =
        1 / (8 * ((N : ℝ) * rigidityEta N)) := by field_simp [hNη_pos.ne']
    exact him1.trans (hrew.symm ▸ (le_div_iff₀ (by positivity)).mpr (by linarith))
  have hη_le_β : rigidityEta N ≤ (N : ℝ) ^ (-(1 : ℝ) / 1000) * β := by
    calc rigidityEta N
        = (N : ℝ) ^ (-(1 : ℝ) / 3 - 5 / 1600) * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 400) := by
          rw [rigidityEta_def, rpow_mul_rpow_nat hNge1]; congr 1; ring
      _ ≤ (N : ℝ) ^ (-(1 : ℝ) / 1000) * β :=
          mul_le_mul (Real.rpow_le_rpow_of_exponent_le hN1_real (by norm_num)) hβ_ge
            (by positivity) (by positivity)
  have h2half : 2 * (N : ℝ) ^ (-(1 : ℝ) / 4000) ≤ 1 := by
    simpa only [neg_div] using h3
  have h800_le : (N : ℝ) ^ (-(1 : ℝ) / 800) ≤ (1 / 2) * (N : ℝ) ^ (-(1 : ℝ) / 1000) := by
    have hmul := mul_le_mul_of_nonneg_left h2half
      (Real.rpow_pos_of_pos hNpos (-(1 : ℝ) / 1000)).le
    have hrew : (N : ℝ) ^ (-(1 : ℝ) / 1000) * (2 * (N : ℝ) ^ (-(1 : ℝ) / 4000)) =
        2 * (N : ℝ) ^ (-(1 : ℝ) / 800) := by
      rw [mul_left_comm, rpow_mul_rpow_nat hNge1]; congr 2; ring
    linarith
  have hsum_le : 2 * (resolventTransform (semicircleReal 0 1) z).im +
      (N : ℝ) ^ (1 / 1600 : ℝ) * B ^ 2 / ((N : ℝ) * rigidityEta N) +
      (N : ℝ) ^ (1 / 1600 : ℝ) * B / Real.sqrt N ≤
      2 * (N : ℝ) ^ (-(1 : ℝ) / 1000) * β := by
    have ht1 : 2 * (resolventTransform (semicircleReal 0 1) z).im ≤
        (1 / 2) * (N : ℝ) ^ (-(1 : ℝ) / 1000) * β := by
      have hsc := im_semicircle_le_div_two_sqrt hE_gt2 hη_pos
      have hβ2 : 2 * Real.sqrt (E - 2) ≤ β :=
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_left _ _)) (by norm_num)).trans
          (norm_stabilityDenom_ge_two_sqrt_max hE_gt2.le hη_pos)
      have h1' : 2 * (resolventTransform (semicircleReal 0 1) z).im ≤
          rigidityEta N / Real.sqrt (E - 2) := by
        have := mul_le_mul_of_nonneg_left hsc (by norm_num : (0 : ℝ) ≤ 2)
        refine this.trans_eq ?_; field_simp
      have h2m_div : 2 * (resolventTransform (semicircleReal 0 1) z).im / β ≤
          (N : ℝ) ^ (-(1 : ℝ) / 800) := by
        calc 2 * (resolventTransform (semicircleReal 0 1) z).im / β
            ≤ (rigidityEta N / Real.sqrt (E - 2)) / (2 * Real.sqrt (E - 2)) :=
              div_le_div₀ (by positivity) h1' (by positivity) hβ2
          _ = rigidityEta N / (2 * Real.sqrt (E - 2) ^ 2) := by ring
          _ = rigidityEta N / (2 * (E - 2)) := by rw [Real.sq_sqrt (by linarith)]
          _ ≤ rigidityEta N / ((N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 200)) :=
              div_le_div_of_nonneg_left hη_pos.le (by positivity) (by linarith)
          _ = (N : ℝ) ^ (-(9 : ℝ) / 1600) := by
              rw [rigidityEta_def, rpow_div_rpow_nat hNge1]; congr 1; ring
          _ ≤ (N : ℝ) ^ (-(1 : ℝ) / 800) :=
              Real.rpow_le_rpow_of_exponent_le hN1_real (by norm_num)
      exact (div_le_iff₀ hβ_pos).mp (h2m_div.trans h800_le)
    have ht2 : (N : ℝ) ^ (1 / 1600 : ℝ) * B ^ 2 / ((N : ℝ) * rigidityEta N) ≤
        (1 / 2) * (N : ℝ) ^ (-(1 : ℝ) / 1000) * β := by
      have hdiv : (N : ℝ) ^ (1 / 1600 : ℝ) * B ^ 2 / ((N : ℝ) * rigidityEta N) / β ≤
          (N : ℝ) ^ (-(1 : ℝ) / 800) := by
        rw [show (N : ℝ) ^ (1 / 1600 : ℝ) * B ^ 2 / ((N : ℝ) * rigidityEta N) / β =
            ((N : ℝ) ^ (1 / 1600 : ℝ) / ((N : ℝ) * rigidityEta N)) * (B ^ 2 / β) by ring]
        calc ((N : ℝ) ^ (1 / 1600 : ℝ) / ((N : ℝ) * rigidityEta N)) * (B ^ 2 / β)
            ≤ ((N : ℝ) ^ (1 / 1600 : ℝ) / ((N : ℝ) * rigidityEta N)) *
                (N : ℝ) ^ ((1 : ℝ) / 3 - 1 / 400) :=
              mul_le_mul_of_nonneg_left hB2_div_β (by positivity)
          _ = (N : ℝ) ^ (-(1 : ℝ) / 800) := by
              rw [hNη_eq, rpow_div_rpow_nat hNge1, rpow_mul_rpow_nat hNge1]; congr 1; ring
      exact (div_le_iff₀ hβ_pos).mp (hdiv.trans h800_le)
    have ht3 : (N : ℝ) ^ (1 / 1600 : ℝ) * B / Real.sqrt N ≤
        (1 / 2) * (N : ℝ) ^ (-(1 : ℝ) / 1000) * β := by
      have hdiv : (N : ℝ) ^ (1 / 1600 : ℝ) * B / Real.sqrt N / β ≤
          (N : ℝ) ^ (-(1 : ℝ) / 800) := by
        rw [show (N : ℝ) ^ (1 / 1600 : ℝ) * B / Real.sqrt N / β =
            ((N : ℝ) ^ (1 / 1600 : ℝ) / Real.sqrt N) * (B / β) by ring]
        calc ((N : ℝ) ^ (1 / 1600 : ℝ) / Real.sqrt N) * (B / β)
            ≤ ((N : ℝ) ^ (1 / 1600 : ℝ) / Real.sqrt N) * (N : ℝ) ^ ((1 : ℝ) / 3 - 1 / 400) :=
              mul_le_mul_of_nonneg_left hB_div_β (by positivity)
          _ = (N : ℝ) ^ (-(1 : ℝ) / 6 - 3 / 1600) := by
              rw [Real.sqrt_eq_rpow, rpow_div_rpow_nat hNge1, rpow_mul_rpow_nat hNge1]
              congr 1; ring
          _ ≤ (N : ℝ) ^ (-(1 : ℝ) / 800) :=
              Real.rpow_le_rpow_of_exponent_le hN1_real (by norm_num)
      exact (div_le_iff₀ hβ_pos).mp (hdiv.trans h800_le)
    linarith [mul_pos (Real.rpow_pos_of_pos hNpos (-(1 : ℝ) / 1000)) hβ_pos]
  have h7_le : 7 / ((N : ℝ) * rigidityEta N) ≤ β := by
    rw [div_le_iff₀ (by positivity)]
    linarith [h4, hprod_ge]
  have h16_le : (N : ℝ) ^ (1 / 10000 : ℝ) *
      (1500 * Real.sqrt (Real.sqrt ((N : ℝ) ^ (-(1 : ℝ) / 1000))) +
        2500 * ((11 * B) * rigidityEta N / β)) ≤ 1 / 16 := by
    have ha : (N : ℝ) ^ (1 / 10000 : ℝ) *
        (1500 * Real.sqrt (Real.sqrt ((N : ℝ) ^ (-(1 : ℝ) / 1000)))) ≤ 1 / 32 := by
      rw [sqrt_rpow_nat hNge1, sqrt_rpow_nat hNge1, mul_left_comm, rpow_mul_rpow_nat hNge1]
      have hexp : (1 / 10000 : ℝ) + -(1 : ℝ) / 1000 / 2 / 2 = -(3 / 20000 : ℝ) := by ring
      rw [hexp]; exact h5
    have hb : (N : ℝ) ^ (1 / 10000 : ℝ) * (2500 * ((11 * B) * rigidityEta N / β)) ≤ 1 / 32 := by
      rw [show (N : ℝ) ^ (1 / 10000 : ℝ) * (2500 * ((11 * B) * rigidityEta N / β)) =
          27500 * ((N : ℝ) ^ (1 / 10000 : ℝ) * rigidityEta N) * (B / β) by ring]
      calc 27500 * ((N : ℝ) ^ (1 / 10000 : ℝ) * rigidityEta N) * (B / β)
          ≤ 27500 * ((N : ℝ) ^ (1 / 10000 : ℝ) * rigidityEta N) *
              (N : ℝ) ^ ((1 : ℝ) / 3 - 1 / 400) :=
            mul_le_mul_of_nonneg_left hB_div_β (by positivity)
        _ = 27500 * (N : ℝ) ^ (-(1 / 3 + 5 / 1600 - 1 / 10000 : ℝ)) := by
            rw [rigidityEta_def, rpow_mul_rpow_nat hNge1, mul_assoc, rpow_mul_rpow_nat hNge1]
            congr 2; ring
        _ ≤ 1 / 32 := h6
    linarith [mul_add ((N : ℝ) ^ (1 / 10000 : ℝ))
      (1500 * Real.sqrt (Real.sqrt ((N : ℝ) ^ (-(1 : ℝ) / 1000))))
      (2500 * ((11 * B) * rigidityEta N / β))]
  exact ⟨by linarith, hE.2, hη_le1.trans (le_trans (by norm_num) (le_max_left _ _)),
    hprod_ge, him_le, hη_le_β, hsum_le, h7_le, h16_le⟩

/-- Complete deterministic geometry and semicircle-scale inequalities on the rigidity net
`[rigidityCutoff N, 310 * N^(1/200)]` at imaginary part `rigidityEta N`. -/
theorem rigidityNet_cover :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      rigidityCutoff N ≤ 300 * (N : ℝ) ^ (1 / 200 : ℝ) ∧
      300 * (N : ℝ) ^ (1 / 200 : ℝ) ≤
        rigidityCutoff N + 2 * (rigidityNetCount N : ℝ) * rigidityEta N ∧
      rigidityNetCount N ≤ 300 * N ∧
      (∀ j : Fin (rigidityNetCount N + 1),
        rigidityCutoff N + (2 * (j : ℝ) + 1) * rigidityEta N ∈
          Set.Icc (rigidityCutoff N) (310 * (N : ℝ) ^ (1 / 200 : ℝ))) ∧
      (∀ E ∈ Set.Icc (rigidityCutoff N) (310 * (N : ℝ) ^ (1 / 200 : ℝ)),
        let z : ℂ := (E : ℂ) + Complex.I * (rigidityEta N : ℂ)
        let β : ℝ := ‖semicircleStabilityDenom 0 1 z‖
        let B : ℝ := max 1 β
        1 ≤ E ∧ E ≤ 310 * (N : ℝ) ^ (1 / 200 : ℝ) ∧
        rigidityEta N ≤ max 10 (4 * E) ∧
        (N : ℝ) ^ (3 / 1600 : ℝ) ≤ (N : ℝ) * rigidityEta N * β ∧
        (resolventTransform (semicircleReal 0 1) z).im ≤
          (1 / 8) * ((N : ℝ) * rigidityEta N)⁻¹ ∧
        rigidityEta N ≤ (N : ℝ) ^ (-(1 : ℝ) / 1000) * β ∧
        2 * (resolventTransform (semicircleReal 0 1) z).im +
            (N : ℝ) ^ (1 / 1600 : ℝ) * B ^ 2 / ((N : ℝ) * rigidityEta N) +
            (N : ℝ) ^ (1 / 1600 : ℝ) * B / Real.sqrt N ≤
          2 * (N : ℝ) ^ (-(1 : ℝ) / 1000) * β ∧
        7 / ((N : ℝ) * rigidityEta N) ≤ β ∧
        (N : ℝ) ^ (1 / 10000 : ℝ) *
            (1500 * Real.sqrt (Real.sqrt ((N : ℝ) ^ (-(1 : ℝ) / 1000))) +
              2500 * ((11 * B) * rigidityEta N / β)) ≤ 1 / 16) := by
  obtain ⟨N1, hN1, h1⟩ :=
    exists_nat_const_mul_rpow_le (C := 8) (c := 1) (α := 3 / 800) (by norm_num) (by norm_num)
  obtain ⟨N2, _, h2⟩ :=
    exists_nat_const_mul_rpow_le (C := 311) (c := 1) (α := 1 / 3 - 1 / 400 - 1 / 200)
      (by norm_num) (by norm_num)
  obtain ⟨N3, _, h3⟩ :=
    exists_nat_const_mul_rpow_le (C := 2) (c := 1) (α := 1 / 4000) (by norm_num) (by norm_num)
  obtain ⟨N4, _, h4⟩ :=
    exists_nat_rpow_ge_const (C := 7) (α := 3 / 1600) (by norm_num)
  obtain ⟨N5, _, h5⟩ :=
    exists_nat_const_mul_rpow_le (C := 1500) (c := 1 / 32) (α := 3 / 20000)
      (by norm_num) (by norm_num)
  obtain ⟨N6, _, h6⟩ :=
    exists_nat_const_mul_rpow_le (C := 27500) (c := 1 / 32)
      (α := 1 / 3 + 5 / 1600 - 1 / 10000) (by norm_num) (by norm_num)
  refine ⟨max (max N1 N2) (max (max N3 N4) (max N5 N6)),
    hN1.trans ((le_max_left _ _).trans (le_max_left _ _)), fun N hN ↦ ?_⟩
  have hN1_le : N1 ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN2_le : N2 ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN3_le : N3 ≤ N :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hN
  have hN4_le : N4 ≤ N :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hN
  have hN5_le : N5 ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  have hN6_le : N6 ≤ N :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  have hNge1 : 1 ≤ N := hN1.trans hN1_le
  obtain ⟨hg1, hg2, hg3, hg4⟩ := rigidityNet_geom hNge1
  exact ⟨hg1, hg2, hg3, hg4, fun E hE ↦
    rigidityNet_point_bounds hNge1 (h1 N hN1_le) (h2 N hN2_le) (h3 N hN3_le)
      (h4 N hN4_le) (h5 N hN5_le) (h6 N hN6_le) hE⟩

end RigidityNet

/-! ### Part 3: Edge Window Asymptotics & Comparison Error Vanishing -/
section EdgeWindowAsymptotics

/-- Deterministic scale, semicircle, and `η`-drop error bounds on the edge window
`|E - 2| ≤ C_E * N^(-2/3 + 1/200)` at upper scale `edgeUpperEta N` and comparison scale
`edgeCmpEta N`. -/
theorem edgeUpper_window_bounds {C_E : ℝ} (_hCE : 0 ≤ C_E) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ E : ℝ,
      |E - 2| ≤ C_E * (N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 200) →
        let z : ℂ := (E : ℂ) + Complex.I * (edgeUpperEta N : ℂ)
        let β : ℝ := ‖semicircleStabilityDenom 0 1 z‖
        let B : ℝ := max 1 β
        let I₀ : ℝ := 10 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240)
        let d₀ : ℝ :=
          2 * ((N : ℝ) ^ (1 / 10000 : ℝ) *
            ((11 * B + 7) * 49 * (Real.sqrt (I₀ / ((N : ℝ) * edgeUpperEta N)) +
              7 / Real.sqrt N))) +
          2 * ((N : ℝ) ^ (1 / 10000 : ℝ) *
            (1500 + 2500 * ((11 * B) * edgeUpperEta N / β)) / ((N : ℝ) * edgeUpperEta N))
        (3 / 2 : ℝ) ≤ E ∧ 1 ≤ E ∧ E ≤ 300 * (N : ℝ) ^ (1 / 200 : ℝ) ∧
        rigidityEta N ≤ edgeUpperEta N ∧ edgeUpperEta N ≤ max 10 (4 * E) ∧
        edgeCmpEta N ≤ edgeUpperEta N ∧ edgeCmpEta N ≤ 1 ∧
        (N : ℝ) ^ (3 / 1600 : ℝ) ≤ (N : ℝ) * edgeUpperEta N * β ∧
        (resolventTransform (semicircleReal 0 1) z).im ≤
          4 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240) ∧
        ‖resolventTransform (semicircleReal 0 1) z + 1‖ ≤
          4 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240) ∧
        2 * (resolventTransform (semicircleReal 0 1) z).im +
            (N : ℝ) ^ (1 / 1600 : ℝ) * B ^ 2 / ((N : ℝ) * edgeUpperEta N) +
            (N : ℝ) ^ (1 / 1600 : ℝ) * B / Real.sqrt N ≤ I₀ ∧
        (0 < edgeDeltaG N ∧ edgeDeltaG N ≤ 1 / 4) ∧
        d₀ + 4 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240) +
          (edgeUpperEta N / edgeCmpEta N) * I₀ ≤ edgeDeltaG N := by
  obtain ⟨N1, hN1, h1⟩ :=
    exists_nat_const_mul_rpow_le (C := C_E) (c := 1) (α := 1 / 300) (by norm_num) (by norm_num)
  obtain ⟨N2, _, h2⟩ :=
    exists_nat_const_mul_rpow_le (C := 1) (c := 1 / 4) (α := 2 / 3 - 1 / 120)
      (by norm_num) (by norm_num)
  obtain ⟨N3, _, h3⟩ :=
    exists_nat_const_mul_rpow_le (C := 6) (c := 1) (α := 1 / 3 - 1 / 240)
      (by norm_num) (by norm_num)
  obtain ⟨N4, _, h4⟩ :=
    exists_nat_const_mul_rpow_le (C := 100) (c := 1 / 4) (α := 1 / 3 - 3 / 80)
      (by norm_num) (by norm_num)
  obtain ⟨N5, _, h5⟩ :=
    exists_nat_const_mul_rpow_le (C := 19404) (c := 1) (α := 3 / 80 - 1 / 10000)
      (by norm_num) (by norm_num)
  obtain ⟨N6, _, h6⟩ :=
    exists_nat_const_mul_rpow_le (C := 58000) (c := 1) (α := 3 / 80 + 1 / 120 - 1 / 10000)
      (by norm_num) (by norm_num)
  refine ⟨max (max N1 N2) (max (max N3 N4) (max N5 N6)),
    hN1.trans ((le_max_left _ _).trans (le_max_left _ _)), fun N hN E hE ↦ ?_⟩
  have hN1_le : N1 ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN2_le : N2 ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN3_le : N3 ≤ N :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hN
  have hN4_le : N4 ≤ N :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hN
  have hN5_le : N5 ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  have hN6_le : N6 ≤ N :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  have hNge1 : 1 ≤ N := hN1.trans hN1_le
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hNge1
  have hN1_real : (1 : ℝ) ≤ N := by exact_mod_cast hNge1
  have hηu_pos : 0 < edgeUpperEta N := edgeUpperEta_pos hNge1
  have hηu_le : edgeUpperEta N ≤ 1 / 4 := by
    have := h2 N hN2_le
    rw [one_mul] at this
    rw [edgeUpperEta_def]; convert this using 2; ring
  have hE_le_ηu : |E - 2| ≤ edgeUpperEta N := by
    have hmul := mul_le_mul_of_nonneg_right (h1 N hN1_le) hηu_pos.le
    rw [one_mul, mul_assoc, edgeUpperEta_def, rpow_mul_rpow_nat hNge1] at hmul
    have hexp : -(1 / 300 : ℝ) + (-(2 : ℝ) / 3 + 1 / 120) = -(2 : ℝ) / 3 + 1 / 200 := by ring
    rw [hexp] at hmul
    exact hE.trans (by simpa only [edgeUpperEta_def] using hmul)
  have hE_abs1 : |E - 2| ≤ 1 := hE_le_ηu.trans (by linarith)
  have hE_sum1 : |E - 2| + edgeUpperEta N ≤ 1 := by linarith
  have hE_32 : (3 / 2 : ℝ) ≤ E := by have := (abs_le.mp hE_le_ηu).1; linarith
  have hE_1 : (1 : ℝ) ≤ E := by linarith
  have hE_300 : E ≤ 300 * (N : ℝ) ^ (1 / 200 : ℝ) := by
    have h1' := (abs_le.mp hE_abs1).2
    have hN200 := one_le_rpow_of_nonneg hNge1 (α := 1 / 200) (by norm_num)
    linarith
  intro z β B I₀ d₀
  have hsqrt_edge : Real.sqrt (|E - 2| + edgeUpperEta N) ≤
      2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240) := by
    have hsum : |E - 2| + edgeUpperEta N ≤ 2 * edgeUpperEta N := by linarith
    have hsq : Real.sqrt (2 * edgeUpperEta N) =
        Real.sqrt 2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240) := by
      rw [Real.sqrt_mul (by norm_num), edgeUpperEta_def, sqrt_rpow_nat hNge1]
      congr 2; ring
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by
      have h : (2 : ℝ) ≤ 2 ^ 2 := by norm_num
      exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq (by norm_num))
    calc Real.sqrt (|E - 2| + edgeUpperEta N)
        ≤ Real.sqrt (2 * edgeUpperEta N) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt 2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240) := hsq
      _ ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240) :=
          mul_le_mul_of_nonneg_right hsqrt2 (by positivity)
  have hβ_le1 : β ≤ 1 := by
    have h1' := norm_stabilityDenom_le_three_sqrt_edge hE_abs1 hηu_pos (by linarith)
    have h2' : 6 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240) ≤ 1 := by
      have := h3 N hN3_le; convert this using 3; ring
    have : 3 * Real.sqrt (|E - 2| + edgeUpperEta N) ≤
        6 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240) := by linarith
    exact h1'.trans (this.trans h2')
  have hB1 : B = 1 := max_eq_left hβ_le1
  have hβ_ge : (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240) ≤ β := by
    have h := norm_stabilityDenom_ge_sqrt_im_of_one_le hE_1 hηu_pos
    have hsq : Real.sqrt (edgeUpperEta N) = (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240) := by
      rw [edgeUpperEta_def, sqrt_rpow_nat hNge1]; congr 1; ring
    exact hsq.symm.trans_le h
  have hNηu_eq : (N : ℝ) * edgeUpperEta N = (N : ℝ) ^ ((1 : ℝ) / 3 + 1 / 120) := by
    rw [edgeUpperEta_def, mul_rpow_nat hNge1]; congr 1; ring
  have hprod_ge : (N : ℝ) ^ (3 / 1600 : ℝ) ≤ (N : ℝ) * edgeUpperEta N * β := by
    rw [hNηu_eq]
    calc (N : ℝ) ^ (3 / 1600 : ℝ)
        ≤ (N : ℝ) ^ ((1 : ℝ) / 3 + 1 / 120 + (-(1 : ℝ) / 3 + 1 / 240)) :=
          Real.rpow_le_rpow_of_exponent_le hN1_real (by norm_num)
      _ = (N : ℝ) ^ ((1 : ℝ) / 3 + 1 / 120) * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240) := by
          rw [rpow_mul_rpow_nat hNge1]
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 3 + 1 / 120) * β :=
          mul_le_mul_of_nonneg_left hβ_ge (by positivity)
  have him_le : (resolventTransform (semicircleReal 0 1) z).im ≤
      4 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240) :=
    (im_semicircle_le_two_sqrt_edge hE_abs1 hηu_pos (by linarith)).trans (by linarith)
  have hm1_le : ‖resolventTransform (semicircleReal 0 1) z + 1‖ ≤
      4 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240) :=
    (norm_semicircle_add_one_le_two_sqrt_edge hE_abs1 hηu_pos hE_sum1).trans (by linarith)
  have hI₀_le : 2 * (resolventTransform (semicircleReal 0 1) z).im +
      (N : ℝ) ^ (1 / 1600 : ℝ) * B ^ 2 / ((N : ℝ) * edgeUpperEta N) +
      (N : ℝ) ^ (1 / 1600 : ℝ) * B / Real.sqrt N ≤ I₀ := by
    have ht1 : (N : ℝ) ^ (1 / 1600 : ℝ) * B ^ 2 / ((N : ℝ) * edgeUpperEta N) ≤
        (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240) := by
      rw [hB1, one_pow, mul_one, hNηu_eq, rpow_div_rpow_nat hNge1]
      exact Real.rpow_le_rpow_of_exponent_le hN1_real (by norm_num)
    have ht2 : (N : ℝ) ^ (1 / 1600 : ℝ) * B / Real.sqrt N ≤
        (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240) := by
      rw [hB1, mul_one, Real.sqrt_eq_rpow, rpow_div_rpow_nat hNge1]
      exact Real.rpow_le_rpow_of_exponent_le hN1_real (by norm_num)
    dsimp only [I₀]; linarith
  have hδ_le : edgeDeltaG N ≤ 1 / 4 := by
    have := h4 N hN4_le; rw [edgeDeltaG_def]; convert this using 3; ring
  have hd_total : d₀ + 4 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240) +
      (edgeUpperEta N / edgeCmpEta N) * I₀ ≤ edgeDeltaG N := by
    have hd1 : 2 * ((N : ℝ) ^ (1 / 10000 : ℝ) *
        ((11 * B + 7) * 49 * (Real.sqrt (I₀ / ((N : ℝ) * edgeUpperEta N)) +
          7 / Real.sqrt N))) ≤ (N : ℝ) ^ (-(1 : ℝ) / 3 + 3 / 80) := by
      have hsq1 : Real.sqrt (I₀ / ((N : ℝ) * edgeUpperEta N)) ≤
          4 * (N : ℝ) ^ (-(1 : ℝ) / 3) := by
        have harg : I₀ / ((N : ℝ) * edgeUpperEta N) ≤ 16 * (N : ℝ) ^ (-(2 : ℝ) / 3) := by
          dsimp only [I₀]
          rw [hNηu_eq, mul_div_assoc, rpow_div_rpow_nat hNge1]
          calc 10 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240 - ((1 : ℝ) / 3 + 1 / 120))
              ≤ 10 * (N : ℝ) ^ (-(2 : ℝ) / 3) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le hN1_real (by norm_num)) (by norm_num)
            _ ≤ 16 * (N : ℝ) ^ (-(2 : ℝ) / 3) := by
                linarith [Real.rpow_pos_of_pos hNpos (-(2 : ℝ) / 3)]
        have h4eq : Real.sqrt (16 * (N : ℝ) ^ (-(2 : ℝ) / 3)) =
            4 * (N : ℝ) ^ (-(1 : ℝ) / 3) := by
          rw [Real.sqrt_mul (by norm_num),
            show Real.sqrt 16 = 4 by
              rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
            sqrt_rpow_nat hNge1]
          congr 2; ring
        exact (Real.sqrt_le_sqrt harg).trans_eq h4eq
      have hsq2 : 7 / Real.sqrt N ≤ 7 * (N : ℝ) ^ (-(1 : ℝ) / 3) := by
        rw [div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hNpos.le]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hN1_real (by norm_num)) (by norm_num)
      have hbr : Real.sqrt (I₀ / ((N : ℝ) * edgeUpperEta N)) + 7 / Real.sqrt N ≤
          11 * (N : ℝ) ^ (-(1 : ℝ) / 3) := by linarith
      rw [hB1]
      have hmul : 2 * ((N : ℝ) ^ (1 / 10000 : ℝ) *
          ((11 * 1 + 7) * 49 * (Real.sqrt (I₀ / ((N : ℝ) * edgeUpperEta N)) +
            7 / Real.sqrt N))) ≤
          19404 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 10000) := by
        calc 2 * ((N : ℝ) ^ (1 / 10000 : ℝ) *
              ((11 * 1 + 7) * 49 * (Real.sqrt (I₀ / ((N : ℝ) * edgeUpperEta N)) +
                7 / Real.sqrt N)))
            ≤ 2 * ((N : ℝ) ^ (1 / 10000 : ℝ) *
                ((11 * 1 + 7) * 49 * (11 * (N : ℝ) ^ (-(1 : ℝ) / 3)))) := by gcongr
          _ = 19404 * ((N : ℝ) ^ (-(1 : ℝ) / 3) * (N : ℝ) ^ (1 / 10000 : ℝ)) := by ring
          _ = 19404 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 10000) := by
              rw [rpow_mul_rpow_nat hNge1]
      refine hmul.trans ?_
      have h5' := mul_le_mul_of_nonneg_right (h5 N hN5_le)
        (Real.rpow_pos_of_pos hNpos (-(1 : ℝ) / 3 + 3 / 80)).le
      rw [one_mul, mul_assoc, rpow_mul_rpow_nat hNge1] at h5'
      convert h5' using 3; ring
    have hd2 : 2 * ((N : ℝ) ^ (1 / 10000 : ℝ) *
        (1500 + 2500 * ((11 * B) * edgeUpperEta N / β)) / ((N : ℝ) * edgeUpperEta N)) ≤
        (N : ℝ) ^ (-(1 : ℝ) / 3 + 3 / 80) := by
      have hη_div_β : edgeUpperEta N / β ≤ 1 := by
        calc edgeUpperEta N / β
            ≤ edgeUpperEta N / (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240) :=
              div_le_div_of_nonneg_left hηu_pos.le (by positivity) hβ_ge
          _ = (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240) := by
              rw [edgeUpperEta_def, rpow_div_rpow_nat hNge1]; congr 1; ring
          _ ≤ 1 := rpow_le_one_of_nonpos hNge1 (by norm_num)
      rw [hB1]
      have hnum : 1500 + 2500 * ((11 * 1) * edgeUpperEta N / β) ≤ 29000 := by
        rw [mul_div_assoc]; nlinarith
      have hmul : 2 * ((N : ℝ) ^ (1 / 10000 : ℝ) *
          (1500 + 2500 * ((11 * 1) * edgeUpperEta N / β)) / ((N : ℝ) * edgeUpperEta N)) ≤
          58000 * (N : ℝ) ^ (1 / 10000 - ((1 : ℝ) / 3 + 1 / 120)) := by
        rw [hNηu_eq, mul_div_right_comm, rpow_div_rpow_nat hNge1]
        have := mul_le_mul_of_nonneg_left hnum
          (Real.rpow_pos_of_pos hNpos (1 / 10000 - ((1 : ℝ) / 3 + 1 / 120))).le
        linarith
      refine hmul.trans ?_
      have h6' := mul_le_mul_of_nonneg_right (h6 N hN6_le)
        (Real.rpow_pos_of_pos hNpos (-(1 : ℝ) / 3 + 3 / 80)).le
      rw [one_mul, mul_assoc, rpow_mul_rpow_nat hNge1] at h6'
      convert h6' using 3; ring
    have h4term : 4 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240) ≤
        4 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 3 / 80) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1_real (by norm_num))
        (by norm_num)
    have hdrop : (edgeUpperEta N / edgeCmpEta N) * I₀ =
        10 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 3 / 80) := by
      dsimp only [I₀]
      rw [edgeUpperEta_def, edgeCmpEta_def, rpow_div_rpow_nat hNge1, mul_left_comm,
        rpow_mul_rpow_nat hNge1]
      congr 2; ring
    have hd_sum : d₀ ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 3 / 80) := by
      dsimp only [d₀]; linarith
    rw [edgeDeltaG_def, hdrop]
    linarith [Real.rpow_pos_of_pos hNpos (-(1 : ℝ) / 3 + 3 / 80)]
  exact ⟨hE_32, hE_1, hE_300,
    Real.rpow_le_rpow_of_exponent_le hN1_real (by norm_num),
    hηu_le.trans (le_trans (by norm_num) (le_max_left _ _)),
    Real.rpow_le_rpow_of_exponent_le hN1_real (by norm_num),
    rpow_le_one_of_nonpos hNge1 (by norm_num),
    hprod_ge, him_le, hm1_le, hI₀_le, ⟨edgeDeltaG_pos hNge1, hδ_le⟩, hd_total⟩

/-- Eventual parameter admissibility for the smoothed-to-sharp edge sandwich and rank-2
perturbation cutoff `32 * R ≤ 1`. -/
theorem eventually_edgeSandwichParams {k : ℕ} (s : Fin k → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      let N := n + 1
      let l : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3) * δ
      (0 < edgeCmpEta N ∧ edgeCmpEta N ≤ 1) ∧
      l ≤ edgeUpperEta N ∧
      (k : ℝ) * (edgeCmpEta N / l) ≤ 1 / 4 ∧
      rigidityCutoff N ≤ edgeWindowCutoff N - l ∧
      (∀ r : Fin k, 2 * l < edgeWindowCutoff N - (2 + (N : ℝ) ^ (-(2 : ℝ) / 3) * (s r + δ))) ∧
      (∀ r : Fin k, 2 * l < edgeWindowCutoff N - (2 + (N : ℝ) ^ (-(2 : ℝ) / 3) * (s r - δ))) ∧
      32 * (2 * (N : ℝ) ^ (-(1 / 2 : ℝ) + 1 / 200)) ≤ 1 := by
  let M_s : ℝ := ∑ r : Fin k, |s r|
  obtain ⟨N1, _, h1⟩ := exists_nat_rpow_ge_const (C := δ) (α := 1 / 120) (by norm_num)
  obtain ⟨N2, _, h2⟩ := exists_nat_const_mul_rpow_le (C := (k : ℝ) / δ) (c := 1 / 4)
    (α := 1 / 40) (by norm_num) (by norm_num)
  obtain ⟨N3, _, h3⟩ := exists_nat_rpow_ge_const (C := 2 * δ) (α := 1 / 200) (by norm_num)
  obtain ⟨N4, _, h4⟩ := exists_nat_rpow_ge_const (C := M_s + 3 * δ + 1) (α := 1 / 200)
    (by norm_num)
  obtain ⟨N5, _, h5⟩ := exists_nat_const_mul_rpow_le (C := 64) (c := 1)
    (α := 1 / 2 - 1 / 200) (by norm_num) (by norm_num)
  filter_upwards [Filter.eventually_ge_atTop (max (max N1 N2) (max N3 (max N4 N5)))] with n hn
  intro N l
  have hNge1 : 1 ≤ N := Nat.succ_pos n
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hNge1
  have hN1_le : N1 ≤ N :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans hn).trans (Nat.le_succ n)
  have hN2_le : N2 ≤ N :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans hn).trans (Nat.le_succ n)
  have hN3_le : N3 ≤ N :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans hn).trans (Nat.le_succ n)
  have hN4_le : N4 ≤ N :=
    (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hn).trans
      (Nat.le_succ n)
  have hN5_le : N5 ≤ N :=
    (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hn).trans
      (Nat.le_succ n)
  have hl_le : l ≤ edgeUpperEta N := by
    calc l = (N : ℝ) ^ (-(2 : ℝ) / 3) * δ := rfl
      _ ≤ (N : ℝ) ^ (-(2 : ℝ) / 3) * (N : ℝ) ^ (1 / 120 : ℝ) :=
          mul_le_mul_of_nonneg_left (h1 N hN1_le) (by positivity)
      _ = edgeUpperEta N := by rw [edgeUpperEta_def, rpow_mul_rpow_nat hNge1]
  have hratio : (k : ℝ) * (edgeCmpEta N / l) ≤ 1 / 4 := by
    have heq : (k : ℝ) * (edgeCmpEta N / l) = ((k : ℝ) / δ) * (N : ℝ) ^ (-(1 / 40 : ℝ)) := by
      dsimp only [l]
      rw [edgeCmpEta_def, show (N : ℝ) ^ (-(2 : ℝ) / 3 - 1 / 40) =
          (N : ℝ) ^ (-(2 : ℝ) / 3) * (N : ℝ) ^ (-(1 / 40 : ℝ)) by
        rw [rpow_mul_rpow_nat hNge1]; congr 1]
      have hpos : (N : ℝ) ^ (-(2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
      field_simp [hpos, hδ.ne']
    rw [heq]; exact h2 N hN2_le
  have hrig : rigidityCutoff N ≤ edgeWindowCutoff N - l := by
    have h2δ : l ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 200) := by
      have hmul := mul_le_mul_of_nonneg_left (h3 N hN3_le)
        (Real.rpow_pos_of_pos hNpos (-(2 : ℝ) / 3)).le
      rw [rpow_mul_rpow_nat hNge1] at hmul
      dsimp only [l]; linarith
    rw [rigidityCutoff_def, edgeWindowCutoff_def]; linarith
  have hwidth_gen (r : Fin k) (c : ℝ) (hc : c ≤ 3 * δ) :
      2 * l < edgeWindowCutoff N - (2 + (N : ℝ) ^ (-(2 : ℝ) / 3) * (s r + c - 2 * δ)) := by
    have hsr : s r ≤ M_s :=
      (le_abs_self (s r)).trans
        (Finset.single_le_sum (fun q _ ↦ abs_nonneg (s q)) (Finset.mem_univ r))
    have hlt : s r + c < (N : ℝ) ^ (1 / 200 : ℝ) := by linarith [h4 N hN4_le]
    have hmul := mul_lt_mul_of_pos_left hlt (Real.rpow_pos_of_pos hNpos (-(2 : ℝ) / 3))
    rw [rpow_mul_rpow_nat hNge1] at hmul
    rw [edgeWindowCutoff_def]; dsimp only [l]; linarith
  have h32 : 32 * (2 * (N : ℝ) ^ (-(1 / 2 : ℝ) + 1 / 200)) ≤ 1 := by
    have h5' := h5 N hN5_le
    have heq : 32 * (2 * (N : ℝ) ^ (-(1 / 2 : ℝ) + 1 / 200)) =
        64 * (N : ℝ) ^ (-(1 / 2 - 1 / 200 : ℝ)) := by
      rw [show -(1 / 2 : ℝ) + 1 / 200 = -(1 / 2 - 1 / 200 : ℝ) by ring]; ring
    rw [heq]; exact h5'
  refine ⟨⟨edgeCmpEta_pos hNge1, rpow_le_one_of_nonpos hNge1 (by norm_num)⟩,
    hl_le, hratio, hrig, fun r ↦ ?_, fun r ↦ ?_, h32⟩
  · simpa [show s r + 3 * δ - 2 * δ = s r + δ by ring] using hwidth_gen r (3 * δ) le_rfl
  · simpa [show s r + δ - 2 * δ = s r - δ by ring] using hwidth_gen r δ (by linarith)

/-- Eventual Poisson tail bound for `edgeSandwichGoodEvent_of_upper_eta` at
`l = N^(-2/3) * δ` and `I₀ = 10 * N^(-1/3 + 1/240)`. -/
theorem eventually_edgeSandwich_htail {k : ℕ} (t : Fin k → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      let N := n + 1
      let l : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3) * δ
      let I₀ : ℝ := 10 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240)
      ∀ r : Fin k,
        (4 * edgeCmpEta N *
          (edgeWindowCutoff N - (2 + (N : ℝ) ^ (-(2 : ℝ) / 3) * t r)) *
          (N : ℝ) * edgeUpperEta N * I₀) / (Real.pi * l ^ 2) ≤ 1 / 4 := by
  let M_t : ℝ := ∑ r : Fin k, |t r|
  obtain ⟨N1, _, h1⟩ := exists_nat_rpow_ge_const (C := M_t) (α := 1 / 200) (by norm_num)
  obtain ⟨N2, _, h2⟩ := exists_nat_const_mul_rpow_le (C := 80 / (Real.pi * δ ^ 2))
    (c := 1 / 4) (α := 3 / 400) (by norm_num) (by norm_num)
  filter_upwards [Filter.eventually_ge_atTop (max N1 N2)] with n hn
  intro N l I₀ r
  have hNge1 : 1 ≤ N := Nat.succ_pos n
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hNge1
  have hN1_le : N1 ≤ N := ((le_max_left _ _).trans hn).trans (Nat.le_succ n)
  have hN2_le : N2 ≤ N := ((le_max_right _ _).trans hn).trans (Nat.le_succ n)
  have htr : -t r ≤ M_t :=
    (neg_le_abs (t r)).trans
      (Finset.single_le_sum (fun q _ ↦ abs_nonneg (t q)) (Finset.mem_univ r))
  have hwidth : edgeWindowCutoff N - (2 + (N : ℝ) ^ (-(2 : ℝ) / 3) * t r) ≤
      2 * (N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 200) := by
    have hmul : (N : ℝ) ^ (-(2 : ℝ) / 3) * (-t r) ≤ (N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 200) := by
      calc (N : ℝ) ^ (-(2 : ℝ) / 3) * (-t r)
          ≤ (N : ℝ) ^ (-(2 : ℝ) / 3) * (N : ℝ) ^ (1 / 200 : ℝ) :=
            mul_le_mul_of_nonneg_left (htr.trans (h1 N hN1_le)) (by positivity)
        _ = (N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 200) := rpow_mul_rpow_nat hNge1 _ _
    rw [edgeWindowCutoff_def]; linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hl_pos : 0 < l := mul_pos (Real.rpow_pos_of_pos hNpos _) hδ
  have hnum_le : 4 * edgeCmpEta N *
      (edgeWindowCutoff N - (2 + (N : ℝ) ^ (-(2 : ℝ) / 3) * t r)) *
      (N : ℝ) * edgeUpperEta N * I₀ ≤
      4 * edgeCmpEta N * (2 * (N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 200)) *
      (N : ℝ) * edgeUpperEta N * I₀ := by
    have h1' : 0 ≤ 4 * edgeCmpEta N := by have := edgeCmpEta_pos hNge1; positivity
    have h2' : 0 ≤ (N : ℝ) * edgeUpperEta N * I₀ := by
      have := edgeUpperEta_pos hNge1; dsimp only [I₀]; positivity
    have hstep := mul_le_mul_of_nonneg_left hwidth h1'
    have hstep2 := mul_le_mul_of_nonneg_right hstep h2'
    linarith
  have hrhs_eq : (4 * edgeCmpEta N * (2 * (N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 200)) *
      (N : ℝ) * edgeUpperEta N * I₀) / (Real.pi * l ^ 2) =
      (80 / (Real.pi * δ ^ 2)) * (N : ℝ) ^ (-(3 / 400 : ℝ)) := by
    dsimp only [I₀, l]
    rw [edgeCmpEta_def, edgeUpperEta_def, mul_pow,
      ← Real.rpow_natCast ((N : ℝ) ^ (-(2 : ℝ) / 3)) 2, ← Real.rpow_mul hNpos.le]
    have hN1eq : (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one (N : ℝ)).symm
    have hnum_eq : 4 * (N : ℝ) ^ (-(2 : ℝ) / 3 - 1 / 40) *
        (2 * (N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 200)) * (N : ℝ) *
        (N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 120) * (10 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240)) =
        80 * (N : ℝ) ^ (-(4 : ℝ) / 3 - 3 / 400) := by
      have hre : 4 * (N : ℝ) ^ (-(2 : ℝ) / 3 - 1 / 40) *
          (2 * (N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 200)) * (N : ℝ) *
          (N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 120) * (10 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240)) =
          80 * ((N : ℝ) ^ (-(2 : ℝ) / 3 - 1 / 40) * (N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 200) *
            (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 120) *
            (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240)) := by
        rw [← hN1eq]; ring
      rw [hre, rpow_mul_rpow_nat hNge1, rpow_mul_rpow_nat hNge1, rpow_mul_rpow_nat hNge1,
        rpow_mul_rpow_nat hNge1]
      congr 2; ring
    rw [hnum_eq, show (-(2 : ℝ) / 3) * (2 : ℕ) = -(4 : ℝ) / 3 by norm_num]
    rw [show (80 * (N : ℝ) ^ (-(4 : ℝ) / 3 - 3 / 400)) /
        (Real.pi * ((N : ℝ) ^ (-(4 : ℝ) / 3) * δ ^ 2)) =
        (80 / (Real.pi * δ ^ 2)) *
          ((N : ℝ) ^ (-(4 : ℝ) / 3 - 3 / 400) / (N : ℝ) ^ (-(4 : ℝ) / 3)) by ring,
      rpow_div_rpow_nat hNge1]
    congr 2; ring
  exact (div_le_div_of_nonneg_right hnum_le (by positivity)).trans
    (hrhs_eq.trans_le (h2 N hN2_le))

private lemma tendsto_const_mul_rpow_neg {C α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ C * ((n + 1 : ℕ) : ℝ) ^ (-α)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-α)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hα).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  simpa only [mul_zero] using h1.const_mul C

/-- Asymptotic vanishing of the edge Green-function comparison error expression as `n → ∞`. -/
theorem tendsto_edgeComparisonErr_zero {C : ℝ} (hC : 0 ≤ C) :
    Tendsto (fun n : ℕ ↦
      let N := n + 1
      Real.sqrt N * (edgeDeltaG N) ^ 2 +
        (Real.sqrt N * edgeCmpEta N)⁻¹ * edgeDeltaG N +
        edgeDeltaG N + (Real.sqrt N)⁻¹ +
        (N : ℝ) ^ 2 * (edgeCmpEta N)⁻¹ ^ 7 * (C * (N : ℝ) ^ (-(20 : ℝ)))) atTop (𝓝 0) := by
  have ht1 : Tendsto (fun n : ℕ ↦ Real.sqrt (n + 1 : ℕ) * (edgeDeltaG (n + 1)) ^ 2)
      atTop (𝓝 0) := by
    refine (tendsto_const_mul_rpow_neg (C := 10000) (α := 11 / 120) (by norm_num)).congr fun n ↦ ?_
    have hN : 1 ≤ n + 1 := Nat.succ_pos n
    have hNpos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr hN
    rw [edgeDeltaG_def, mul_pow, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast (((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3 + 3 / 80)) 2,
      ← Real.rpow_mul hNpos.le, mul_left_comm, rpow_mul_rpow_nat hN]
    norm_num
  have ht2 : Tendsto (fun n : ℕ ↦
      (Real.sqrt (n + 1 : ℕ) * edgeCmpEta (n + 1))⁻¹ * edgeDeltaG (n + 1)) atTop (𝓝 0) := by
    refine (tendsto_const_mul_rpow_neg (C := 100) (α := 5 / 48) (by norm_num)).congr fun n ↦ ?_
    have hN : 1 ≤ n + 1 := Nat.succ_pos n
    have hNpos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr hN
    rw [edgeCmpEta_def, edgeDeltaG_def, Real.sqrt_eq_rpow, rpow_mul_rpow_nat hN,
      ← Real.rpow_neg hNpos.le, mul_left_comm, rpow_mul_rpow_nat hN]
    congr 2; ring
  have ht3 : Tendsto (fun n : ℕ ↦ edgeDeltaG (n + 1)) atTop (𝓝 0) := by
    refine (tendsto_const_mul_rpow_neg (C := 100) (α := 71 / 240) (by norm_num)).congr fun n ↦ ?_
    rw [edgeDeltaG_def]; congr 2; ring
  have ht4 : Tendsto (fun n : ℕ ↦ (Real.sqrt (n + 1 : ℕ))⁻¹) atTop (𝓝 0) := by
    refine (tendsto_const_mul_rpow_neg (C := 1) (α := 1 / 2) (by norm_num)).congr fun n ↦ ?_
    have hNpos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    rw [one_mul, Real.sqrt_eq_rpow, ← Real.rpow_neg hNpos.le]
  have ht5 : Tendsto (fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ) ^ 2 * (edgeCmpEta (n + 1))⁻¹ ^ 7 *
        (C * ((n + 1 : ℕ) : ℝ) ^ (-(20 : ℝ)))) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ ?_) (fun n ↦ le_rfl)
      ((tendsto_const_mul_rpow_neg (C := C) (α := 1579 / 120) (by norm_num)).congr fun n ↦ ?_)
    · have hN := Nat.succ_pos n
      have := edgeCmpEta_pos hN
      positivity
    · have hN : 1 ≤ n + 1 := Nat.succ_pos n
      have hNpos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr hN
      rw [edgeCmpEta_def, ← Real.rpow_neg hNpos.le,
        ← Real.rpow_natCast (((n + 1 : ℕ) : ℝ) ^ (-(-(2 : ℝ) / 3 - 1 / 40))) 7,
        ← Real.rpow_mul hNpos.le,
        ← Real.rpow_natCast ((n + 1 : ℕ) : ℝ) 2,
        rpow_mul_rpow_nat hN, mul_left_comm, ← mul_assoc, mul_assoc,
        rpow_mul_rpow_nat hN]
      congr 2; norm_num
  simpa only [add_zero] using (((ht1.add ht2).add ht3).add ht4).add ht5

end EdgeWindowAsymptotics

end ProbabilityTheory
