module

public import PaperLib.Analysis.FunctionalSpaces.SobolevInequality

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Radial Cutoff Approximation and Whole-Space Sobolev Embeddings

Smooth radial cutoff approximation theorems on finite-dimensional real normed spaces with additive
Haar measure, upgrading compactly supported `C¹` Sobolev and Gagliardo--Nirenberg inequalities to
whole-space `C¹` functions under minimal `MemLp u q μ` integrability (`0 < q ≤ r*`), eliminating
extraneous `MemLp u r μ` assumptions.

## Main declarations

* `MeasureTheory.inv_coe_eq_ofReal_interp`: lifts a real reciprocal interpolation identity
  `p⁻¹ = (1 - θ) * q⁻¹ + θ * s⁻¹` into `ℝ≥0∞`.
* `MeasureTheory.eLpNorm_le_of_hasCompactSupport_cutoff_annulus`: passes a compact-support
  `L^r`-gradient bound to `C¹` maps with `MemLp u q μ` in the annulus-decay regime `r ≤ q` and
  `dim E * (r⁻¹ - q⁻¹) ≤ 1`.
* `MeasureTheory.eLpNorm_le_of_hasCompactSupport_cutoff_young`: passes a compact-support
  `L^r`-gradient bound to `C¹` maps with `MemLp u q μ` in the subcritical regime `0 < q < r < s`
  via cutoff powers and weighted Young absorption.
* `MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq_inner_of_memLp_le`: whole-space
  Gagliardo--Nirenberg--Sobolev inequality (`1 ≤ r < dim E`, Hilbert codomain) assuming only
  `ContDiff ℝ 1 u` and `MemLp u q μ` for `0 < q ≤ r*`.
* `MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq_of_memLp_le`: finite-dimensional Banach-codomain
  version of `eLpNorm_le_eLpNorm_fderiv_of_eq_inner_of_memLp_le`.
-/

public section
noncomputable section
namespace MeasureTheory

open Filter Module Set
open scoped ENNReal NNReal Topology

/-! ### Exponent interpolation and Young absorption helpers -/

/-- Lifts a real reciprocal interpolation identity `p⁻¹ = (1 - θ) * q⁻¹ + θ * s⁻¹` for positive
`ℝ≥0` exponents and `θ ∈ [0, 1]` into `ℝ≥0∞`. -/
theorem inv_coe_eq_ofReal_interp {p q s : ℝ≥0} {θ : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : 0 < s)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hrel : (p : ℝ)⁻¹ = (1 - θ) * (q : ℝ)⁻¹ + θ * (s : ℝ)⁻¹) :
    (p : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 - θ) * (q : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (s : ℝ≥0∞)⁻¹ := by
  rw [← ENNReal.ofReal_coe_nnreal (p := p), ← ENNReal.ofReal_inv_of_pos (mod_cast hp), hrel,
    ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hθ1) (by positivity))
      (mul_nonneg hθ0 (by positivity)), ENNReal.ofReal_mul (sub_nonneg.mpr hθ1),
    ENNReal.ofReal_mul hθ0, ENNReal.ofReal_inv_of_pos (mod_cast hq),
    ENNReal.ofReal_inv_of_pos (mod_cast hs), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

private lemma le_of_le_add_mul_rpow {X A ε α η : ℝ} (hX : 0 ≤ X) (hε : 0 ≤ ε) (hα0 : 0 < α)
    (hα1 : α < 1) (hle : X ≤ A + ε * X ^ α) (hη0 : 0 < η) :
    (1 - α * η) * X ≤ A + (1 - α) * (ε / η ^ α) ^ (1 / (1 - α)) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hηα : 0 < η ^ α := Real.rpow_pos_of_pos hη0 α
  have hyoung := Real.geom_mean_le_arith_mean2_weighted hα0.le h1α.le (mul_nonneg hη0.le hX)
    (Real.rpow_nonneg (div_nonneg hε hηα.le) (1 / (1 - α))) (add_sub_cancel α 1)
  have hprod : (η * X) ^ α * ((ε / η ^ α) ^ (1 / (1 - α))) ^ (1 - α) = ε * X ^ α := by
    rw [Real.mul_rpow hη0.le hX, ← Real.rpow_mul (div_nonneg hε hηα.le),
      one_div_mul_cancel h1α.ne', Real.rpow_one, mul_right_comm, mul_div_cancel₀ _ hηα.ne']
  rw [hprod] at hyoung
  linarith

private lemma cutoff_pow_young_params {q r s : ℝ≥0} (hq : 0 < q) (hqr : q < r) (hrs : r < s) :
    ∃ (θ : ℝ) (m : ℕ), 0 < θ ∧ θ < 1 ∧ (r : ℝ)⁻¹ = (1 - θ) * (q : ℝ)⁻¹ + θ * (s : ℝ)⁻¹ ∧
      1 ≤ m ∧ (m : ℝ) * θ ≤ (m : ℝ) - 1 := by
  have hq0 : (0 : ℝ) < q := mod_cast hq
  have hr0 : (0 : ℝ) < r := hq0.trans (mod_cast hqr)
  have hs0 : (0 : ℝ) < s := hr0.trans (mod_cast hrs)
  set a := (q : ℝ)⁻¹; set b := (r : ℝ)⁻¹; set c := (s : ℝ)⁻¹
  have hab : b < a := (inv_lt_inv₀ hr0 hq0).mpr (mod_cast hqr)
  have hbc : c < b := (inv_lt_inv₀ hs0 hr0).mpr (mod_cast hrs)
  have hac : c < a := hbc.trans hab
  let θ : ℝ := (a - b) / (a - c)
  have hθ0 : 0 < θ := div_pos (sub_pos.mpr hab) (sub_pos.mpr hac)
  have hθ1 : θ < 1 := (div_lt_one (sub_pos.mpr hac)).mpr (sub_lt_sub_left hbc _)
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  let m : ℕ := Nat.ceil (1 - θ)⁻¹ + 1
  refine ⟨θ, m, hθ0, hθ1, ?_, Nat.le_add_left 1 _, ?_⟩
  · have := (sub_pos.mpr hac).ne'; dsimp [θ]; field_simp; ring
  · have hle : (1 - θ)⁻¹ ≤ (m : ℝ) := (Nat.le_ceil _).trans (by dsimp [m]; push_cast; linarith)
    linarith [(inv_mul_cancel₀ h1θ.ne').symm.trans_le (mul_le_mul_of_nonneg_right hle h1θ.le)]

/-! ### Standard radial bump and cutoff-power estimates -/

private abbrev stdBump (E : Type*) [NormedAddCommGroup E] :
    ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩

private abbrev cutoffPow {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [SMul ℝ F] (m k : ℕ) (u : E → F) (x : E) : F :=
  (stdBump E (((k : ℝ) + 1)⁻¹ • x)) ^ m • u x

private lemma exists_fderiv_stdBump_bound (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ B₁ : ℝ, 0 ≤ B₁ ∧ ∀ x : E, ‖fderiv ℝ (stdBump E : E → ℝ) x‖ ≤ B₁ := by
  obtain ⟨B₁, hB₁⟩ := (((stdBump E).contDiff (n := 2)).continuous_fderiv
    (by norm_num)).bounded_above_of_compact_support ((stdBump E).hasCompactSupport.fderiv (𝕜 := ℝ))
  exact ⟨max B₁ 0, le_max_right _ _, fun x ↦ (hB₁ x).trans (le_max_left _ _)⟩

section CutoffApproximation

private lemma tendsto_cutoffPow {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ} (u : E → F) (x : E) :
    Tendsto (fun k : ℕ ↦ cutoffPow m k u x) atTop (𝓝 (u x)) := by
  have ht : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ • x) atTop (𝓝 (0 : E)) := by
    simpa only [one_div, zero_smul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const x
  exact tendsto_const_nhds.congr' (by
    filter_upwards [ht.eventually (stdBump E).eventuallyEq_one] with k hk; simp [cutoffPow, hk])

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E)

private lemma cutoffPow_props {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : E → F} (hu : ContDiff ℝ 1 u) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    ContDiff ℝ 1 (cutoffPow m k u) ∧ HasCompactSupport (cutoffPow m k u) ∧
      ∀ q : ℝ≥0∞, eLpNorm (cutoffPow m k u) q μ ≤ eLpNorm u q μ := by
  have hcd : ContDiff ℝ 1 (cutoffPow m k u) :=
    ((((stdBump E).contDiff (n := 1)).comp (contDiff_const_smul _)).pow m).smul hu
  refine ⟨hcd, (((stdBump E).hasCompactSupport.comp_smul
    (by positivity : ((k : ℝ) + 1)⁻¹ ≠ 0)).comp_left
    (zero_pow (Nat.one_le_iff_ne_zero.mp hm))).smul_right, fun q ↦
    eLpNorm_mono hcd.continuous.aestronglyMeasurable fun x ↦ by
      rw [cutoffPow, norm_smul, Real.norm_of_nonneg (pow_nonneg (stdBump E).nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (stdBump E).nonneg (stdBump E).le_one)⟩

private lemma eLpNorm_fderiv_cutoffPow_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : E → F} (hu : ContDiff ℝ 1 u) {q r s : ℝ≥0} {θ : ℝ} (hr : 1 ≤ r) (hq : 0 < q) (hs : 0 < s)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hrel : (r : ℝ)⁻¹ = (1 - θ) * (q : ℝ)⁻¹ + θ * (s : ℝ)⁻¹)
    {m : ℕ} (hm : 1 ≤ m) (hmθ : (m : ℝ) * θ ≤ (m : ℝ) - 1) {B₁ : ℝ} (hB₁0 : 0 ≤ B₁)
    (hB₁ : ∀ x : E, ‖fderiv ℝ (stdBump E : E → ℝ) x‖ ≤ B₁) (k : ℕ) :
    eLpNorm (fderiv ℝ (cutoffPow m k u)) r μ ≤ eLpNorm (fderiv ℝ u) r μ +
      ENNReal.ofReal ((k : ℝ) + 1)⁻¹ * (ENNReal.ofReal ((m : ℝ) * B₁) * eLpNorm u q μ ^ (1 - θ)) *
        eLpNorm (cutoffPow m k u) s μ ^ θ := by
  set R : ℝ := (k : ℝ) + 1; have hR : 0 < R := by positivity
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hg_cd : ContDiff ℝ 1 (cutoffPow m k u) := (cutoffPow_props μ hu hm k).1
  have hpt (x : E) : ‖fderiv ℝ (cutoffPow m k u) x‖ ≤
      ‖fderiv ℝ u x‖ + (R⁻¹ * ((m : ℝ) * B₁)) * (‖cutoffPow m k u x‖ ^ θ * ‖u x‖ ^ (1 - θ)) := by
    have hφ := (((stdBump E).contDiff (n := 1)).differentiable one_ne_zero
      (R⁻¹ • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul R⁻¹)
    have hpow : HasFDerivAt (fun y : E ↦ (stdBump E (R⁻¹ • y)) ^ m)
        (((m : ℝ) * (stdBump E (R⁻¹ • x)) ^ (m - 1)) • ((fderiv ℝ (stdBump E : E → ℝ)
          (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ E))) x := by
      simpa [mul_smul] using hφ.pow m
    change ‖fderiv ℝ ((fun y : E ↦ (stdBump E (R⁻¹ • y)) ^ m) • u) x‖ ≤ _
    rw [(hpow.smul (hu.differentiable one_ne_zero x).hasFDerivAt).fderiv]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (stdBump E).nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (stdBump E).nonneg (stdBump E).le_one)
    · have hχnn : 0 ≤ stdBump E (R⁻¹ • x) := (stdBump E).nonneg
      have hchi_le : (stdBump E (R⁻¹ • x)) ^ (m - 1) ≤ ((stdBump E (R⁻¹ • x)) ^ m) ^ θ := by
        rcases eq_or_lt_of_le hχnn with h0 | hpos
        · have : 2 ≤ m := Nat.succ_le_of_lt (by exact_mod_cast (show (1 : ℝ) < m by nlinarith))
          rw [← h0, zero_pow (by omega), zero_pow (by omega), Real.zero_rpow hθ0.ne']
        · rw [← Real.rpow_natCast _ (m - 1), ← Real.rpow_natCast _ m, ← Real.rpow_mul hpos.le,
            Nat.cast_sub hm, Nat.cast_one]
          exact Real.rpow_le_rpow_of_exponent_ge hpos (stdBump E).le_one hmθ
      rw [show ‖cutoffPow m k u x‖ ^ θ * ‖u x‖ ^ (1 - θ) =
            ((stdBump E (R⁻¹ • x)) ^ m) ^ θ * ‖u x‖ by
          rw [show ‖cutoffPow m k u x‖ = (stdBump E (R⁻¹ • x)) ^ m * ‖u x‖ by
                dsimp [cutoffPow, R]; rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hχnn _)],
            Real.mul_rpow (pow_nonneg hχnn _) (norm_nonneg _), mul_assoc,
            ← Real.rpow_add' (norm_nonneg _) (by linarith), add_sub_cancel, Real.rpow_one]]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      simp only [ContinuousLinearMap.smulRight_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_smul, norm_smul,
        Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg m) (pow_nonneg hχnn _)),
        Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
      have hv := ((fderiv ℝ (stdBump E : E → ℝ) (R⁻¹ • x)).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hB₁ _) (norm_nonneg _))
      calc (m : ℝ) * (stdBump E (R⁻¹ • x)) ^ (m - 1) *
              (R⁻¹ * ‖fderiv ℝ (stdBump E : E → ℝ) (R⁻¹ • x) v‖) * ‖u x‖
          ≤ (m : ℝ) * ((stdBump E (R⁻¹ • x)) ^ m) ^ θ * (R⁻¹ * (B₁ * ‖v‖)) * ‖u x‖ := by gcongr
        _ = R⁻¹ * ((m : ℝ) * B₁) * (((stdBump E (R⁻¹ • x)) ^ m) ^ θ * ‖u x‖) * ‖v‖ := by ring
  have hadd := (eLpNorm_mono_real (μ := μ)
    (hg_cd.continuous_fderiv one_ne_zero).aestronglyMeasurable hpt).trans
    (eLpNorm_add_le (μ := μ) (f := fun x ↦ ‖fderiv ℝ u x‖)
      (g := fun x ↦ (R⁻¹ * ((m : ℝ) * B₁)) * (‖cutoffPow m k u x‖ ^ θ * ‖u x‖ ^ (1 - θ)))
      (show (1 : ℝ≥0∞) ≤ r by exact_mod_cast hr))
  rw [eLpNorm_norm _ (hu.continuous_fderiv one_ne_zero).aestronglyMeasurable] at hadd
  refine hadd.trans (add_le_add_right ?_ _)
  have hpm : AEStronglyMeasurable (fun x ↦ ‖cutoffPow m k u x‖ ^ θ * ‖u x‖ ^ (1 - θ)) μ :=
    ((hg_cd.continuous.norm.rpow_const fun _ ↦ Or.inr hθ0.le).mul
      (hu.continuous.norm.rpow_const fun _ ↦ Or.inr h1θ.le)).aestronglyMeasurable
  have htr : ENNReal.HolderTriple ((s : ℝ≥0∞) / ENNReal.ofReal θ)
      ((q : ℝ≥0∞) / ENNReal.ofReal (1 - θ)) (r : ℝ≥0∞) := ⟨by
    rw [ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top) (Or.inl (ENNReal.ofReal_pos.2 hθ0).ne'),
      ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top) (Or.inl (ENNReal.ofReal_pos.2 h1θ).ne'),
      div_eq_mul_inv, div_eq_mul_inv, add_comm]
    exact (inv_coe_eq_ofReal_interp (zero_lt_one.trans_le hr) hq hs hθ0.le hθ1.le hrel).symm⟩
  have hgm : AEStronglyMeasurable (cutoffPow m k u) μ := hg_cd.continuous.aestronglyMeasurable
  have hum : AEStronglyMeasurable u μ := hu.continuous.aestronglyMeasurable
  have hhold : eLpNorm (fun x ↦ ‖cutoffPow m k u x‖ ^ θ * ‖u x‖ ^ (1 - θ)) r μ ≤
      eLpNorm (cutoffPow m k u) s μ ^ θ * eLpNorm u q μ ^ (1 - θ) := by
    rw [← eLpNorm_eNorm _ hpm, show (fun x ↦ ‖‖cutoffPow m k u x‖ ^ θ * ‖u x‖ ^ (1 - θ)‖ₑ) =
      (fun x ↦ ‖cutoffPow m k u x‖ₑ ^ θ * ‖u x‖ₑ ^ (1 - θ)) by
        ext x; rw [Real.eNorm_eq_ofReal (by positivity), ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hθ0.le,
          ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) h1θ.le, ofReal_norm, ofReal_norm]]
    exact (eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal (hgm.eNorm.pow_const _).aestronglyMeasurable
      (hum.eNorm.pow_const _).aestronglyMeasurable).trans_eq (by
        rw [eLpNorm_eNorm_rpow _ hgm hθ0, eLpNorm_eNorm_rpow u hum h1θ,
          ENNReal.div_mul_cancel (ENNReal.ofReal_pos.2 hθ0).ne' ENNReal.ofReal_ne_top,
          ENNReal.div_mul_cancel (ENNReal.ofReal_pos.2 h1θ).ne' ENNReal.ofReal_ne_top])
  rw [show (fun x ↦ (R⁻¹ * ((m : ℝ) * B₁)) * (‖cutoffPow m k u x‖ ^ θ * ‖u x‖ ^ (1 - θ))) =
        (R⁻¹ * ((m : ℝ) * B₁)) • (fun x ↦ ‖cutoffPow m k u x‖ ^ θ * ‖u x‖ ^ (1 - θ)) from rfl,
    eLpNorm_const_smul, Real.eNorm_eq_ofReal (by positivity), ENNReal.ofReal_mul (by positivity)]
  exact (mul_le_mul_right hhold _).trans_eq (by ring)

private lemma eLpNorm_le_of_cutoffPow_young {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {C_pre A D : ℝ≥0∞} (hC_nt : C_pre ≠ ∞) (hA_nt : A ≠ ∞) (hD_nt : D ≠ ∞) {θ α : ℝ}
    (hθ0 : 0 ≤ θ) (hα0 : 0 < α) (hα1 : α < 1) {m : ℕ} (hm : 1 ≤ m) {u : E → F} (hu : ContDiff ℝ 1 u)
    {p : ℝ≥0} {X : ℕ → ℝ≥0∞} (hX_nt : ∀ k, X k ≠ ∞)
    (hX_rec : ∀ k : ℕ, X k ≤ A + ENNReal.ofReal ((k : ℝ) + 1)⁻¹ * D * X k ^ α)
    (hle : ∀ k : ℕ, eLpNorm (cutoffPow m k u) p μ ≤ C_pre * X k ^ θ) :
    eLpNorm u p μ ≤ C_pre * A ^ θ := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hX_real (k : ℕ) :
      (X k).toReal ≤ A.toReal + (D.toReal / ((k : ℝ) + 1)) * (X k).toReal ^ α := by
    have h2 : ENNReal.ofReal ((k : ℝ) + 1)⁻¹ * D * X k ^ α ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD_nt)
        (ENNReal.rpow_ne_top_of_nonneg hα0.le (hX_nt k))
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hA_nt, h2⟩) (hX_rec k)
    rw [ENNReal.toReal_add hA_nt h2, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ← ENNReal.toReal_rpow] at h
    exact h.trans_eq (by ring)
  have hη (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
      eLpNorm u p μ ≤ C_pre * ENNReal.ofReal (A.toReal / (1 - α * η)) ^ θ := by
    have h1αη : 0 < 1 - α * η := by nlinarith
    let rhs (k : ℕ) : ℝ :=
      (A.toReal + (1 - α) * ((D.toReal / ((k : ℝ) + 1)) / η ^ α) ^ (1 / (1 - α))) /
        (1 - α * η)
    have hXk (k : ℕ) : X k ≤ ENNReal.ofReal (rhs k) := by
      rw [← ENNReal.ofReal_toReal (hX_nt k)]
      exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' h1αη).mpr (le_of_le_add_mul_rpow
        ENNReal.toReal_nonneg (by positivity) hα0 hα1 (hX_real k) hη0))
    have hrpow : Tendsto (fun k : ℕ ↦ ((D.toReal / ((k : ℝ) + 1)) / η ^ α) ^ (1 / (1 - α)))
        atTop (𝓝 0) := by
      have hc := (Real.continuousAt_rpow_const 0 (1 / (1 - α))
        (Or.inr (one_div_pos.mpr h1α).le)).tendsto
      rw [Real.zero_rpow (one_div_pos.mpr h1α).ne'] at hc
      exact hc.comp (by simpa [div_eq_mul_inv] using
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul D.toReal).div_const (η ^ α))
    have hrhs_tend : Tendsto rhs atTop (𝓝 (A.toReal / (1 - α * η))) := by
      simpa [rhs] using ((tendsto_const_nhds (x := A.toReal)).add
        (hrpow.const_mul (1 - α))).div_const (1 - α * η)
    have hlim : Tendsto (fun k : ℕ ↦ C_pre * ENNReal.ofReal (rhs k) ^ θ) atTop
        (𝓝 (C_pre * ENNReal.ofReal (A.toReal / (1 - α * η)) ^ θ)) :=
      ENNReal.Tendsto.const_mul
        ((ENNReal.continuous_rpow_const (y := θ)).continuousAt.tendsto.comp
          (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hrhs_tend)) (Or.inr hC_nt)
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
      (fun k ↦ (cutoffPow_props μ hu hm k).1.continuous.aestronglyMeasurable) u
      hu.continuous.aestronglyMeasurable (.of_forall fun x ↦ tendsto_cutoffPow u x)).trans ?_
    exact (liminf_le_liminf (.of_forall fun k ↦ (hle k).trans
      (mul_le_mul_right (ENNReal.rpow_le_rpow (hXk k) hθ0) _))).trans_eq hlim.liminf_eq
  have hc : ContinuousAt (fun η : ℝ ↦ A.toReal / (1 - α * η)) 0 :=
    continuousAt_const.div (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
      (by norm_num)
  have h0 : Tendsto (fun η : ℝ ↦ ENNReal.ofReal (A.toReal / (1 - α * η))) (𝓝[>] 0) (𝓝 A) := by
    simpa [Function.comp_def, ENNReal.ofReal_toReal hA_nt] using
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hc.tendsto).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto (ENNReal.Tendsto.const_mul
    ((ENNReal.continuous_rpow_const (y := θ)).continuousAt.tendsto.comp h0) (Or.inr hC_nt))
    (eventually_nhdsWithin_iff.mpr <|
      Filter.Eventually.mono (Iio_mem_nhds zero_lt_one) fun η hη1 hη0 ↦ hη η hη0 hη1)

/-- **Annulus-decay cutoff approximation**: if a compact-support `L^r`-gradient bound
`eLpNorm g p μ ≤ C_pre * eLpNorm (fderiv ℝ g) r μ ^ θ` holds for every compactly supported `C¹`
map `g` with `eLpNorm g q μ ≤ eLpNorm u q μ`, and `r ≤ q` satisfies
`dim E * (r⁻¹ - q⁻¹) ≤ 1`, then the same bound holds for any `C¹` map `u` with `MemLp u q μ`. -/
theorem eLpNorm_le_of_hasCompactSupport_cutoff_annulus [μ.IsAddHaarMeasure]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {C_pre : ℝ≥0∞} (hC_nt : C_pre ≠ ∞)
    {θ : ℝ} (hθ0 : 0 ≤ θ) {p q r : ℝ≥0} (hr : 1 ≤ r) (hrq : r ≤ q)
    (hexp : (finrank ℝ E : ℝ) * ((r : ℝ)⁻¹ - (q : ℝ)⁻¹) ≤ 1)
    {u : E → F} (hu : ContDiff ℝ 1 u) (hmem : MemLp u q μ)
    (hcpt : ∀ g : E → F, ContDiff ℝ 1 g → HasCompactSupport g → eLpNorm g q μ ≤ eLpNorm u q μ →
      eLpNorm g p μ ≤ C_pre * eLpNorm (fderiv ℝ g) r μ ^ θ) :
    eLpNorm u p μ ≤ C_pre * eLpNorm (fderiv ℝ u) r μ ^ θ := by
  obtain ⟨B₁, hB₁0, hB₁⟩ := exists_fderiv_stdBump_bound E
  let A (k : ℕ) : Set E :=
    Metric.closedBall (0 : E) (2 * ((k : ℝ) + 1)) \ Metric.ball (0 : E) ((k : ℝ) + 1)
  have hAm (k : ℕ) : MeasurableSet (A k) := measurableSet_closedBall.diff measurableSet_ball
  have hstep (k : ℕ) : eLpNorm (fderiv ℝ (cutoffPow 1 k u)) r μ ≤
      eLpNorm (fderiv ℝ u) r μ +
        ENNReal.ofReal (B₁ / ((k : ℝ) + 1)) * eLpNorm ((A k).indicator u) r μ := by
    set R : ℝ := (k : ℝ) + 1; have hR : 0 < R := by positivity
    have hcd : ContDiff ℝ 1 (cutoffPow 1 k u) := (cutoffPow_props μ hu le_rfl k).1
    have hpt (x : E) : ‖fderiv ℝ (cutoffPow 1 k u) x‖ ≤
        ‖fderiv ℝ u x‖ + (B₁ / R) * ‖(A k).indicator u x‖ := by
      have hφ := (((stdBump E).contDiff (n := 1)).differentiable one_ne_zero
        (R⁻¹ • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul R⁻¹)
      rw [show cutoffPow 1 k u = ((stdBump E : E → ℝ) ∘ HSMul.hSMul R⁻¹) • u by
          ext y; simp [cutoffPow, R],
        (hφ.smul (hu.differentiable one_ne_zero x).hasFDerivAt).fderiv]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [Function.comp_apply, norm_smul, Real.norm_of_nonneg (stdBump E).nonneg]
        exact mul_le_of_le_one_left (norm_nonneg _) (stdBump E).le_one
      · by_cases hx : x ∈ A k
        · rw [Set.indicator_of_mem hx]
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
          simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
            FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, map_smul, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
          have hv := ((fderiv ℝ (stdBump E : E → ℝ) (R⁻¹ • x)).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right (hB₁ _) (norm_nonneg _))
          calc R⁻¹ * ‖fderiv ℝ (stdBump E : E → ℝ) (R⁻¹ • x) v‖ * ‖u x‖
              ≤ R⁻¹ * (B₁ * ‖v‖) * ‖u x‖ := by gcongr
            _ = B₁ / R * ‖u x‖ * ‖v‖ := by ring
        · have hzero : fderiv ℝ (stdBump E : E → ℝ) (R⁻¹ • x) = 0 := by
            simp only [A, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right,
              not_and, not_not] at hx
            by_cases hle' : ‖x‖ ≤ 2 * R
            · have hm : R⁻¹ • x ∈ Metric.ball (0 : E) 1 := by
                rw [Metric.mem_ball, dist_zero_right, norm_smul,
                  Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_lt_iff₀ hR, mul_one]
                exact hx hle'
              have hconst : (stdBump E : E → ℝ) =ᶠ[𝓝 (R⁻¹ • x)] fun _ ↦ (1 : ℝ) :=
                Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hm) fun y hy ↦
                  (stdBump E).one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
              simpa using hconst.fderiv_eq
            · have hm : R⁻¹ • x ∈ (Metric.closedBall (0 : E) 2)ᶜ := by
                rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, norm_smul,
                  Real.norm_of_nonneg (inv_nonneg.mpr hR.le), not_le, lt_inv_mul_iff₀ hR]
                linarith [lt_of_not_ge hle']
              have hconst : (stdBump E : E → ℝ) =ᶠ[𝓝 (R⁻¹ • x)] fun _ ↦ (0 : ℝ) :=
                Filter.eventually_of_mem (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hm)
                  fun y hy ↦ image_eq_zero_of_notMem_tsupport (by rwa [(stdBump E).tsupport_eq])
              simpa using hconst.fderiv_eq
          simp [hzero, Set.indicator_of_notMem hx]
    have hadd := (eLpNorm_mono_real (μ := μ)
      (hcd.continuous_fderiv one_ne_zero).aestronglyMeasurable hpt).trans
      (eLpNorm_add_le (μ := μ) (f := fun x ↦ ‖fderiv ℝ u x‖)
        (g := fun x ↦ (B₁ / R) * ‖(A k).indicator u x‖)
        (show (1 : ℝ≥0∞) ≤ r by exact_mod_cast hr))
    rw [eLpNorm_norm _ (hu.continuous_fderiv one_ne_zero).aestronglyMeasurable] at hadd
    refine hadd.trans (add_le_add_right ?_ _)
    rw [show (fun x ↦ (B₁ / R) * ‖(A k).indicator u x‖) =
          (B₁ / R) • (fun x ↦ ‖(A k).indicator u x‖) from rfl,
      eLpNorm_const_smul, Real.eNorm_eq_ofReal (by positivity),
      eLpNorm_norm _ (hu.continuous.aestronglyMeasurable.indicator (hAm k))]
  have hderiv_ex : ∃ ε : ℕ → ℝ≥0∞, Tendsto ε atTop (𝓝 0) ∧
      ∀ k : ℕ, eLpNorm (fderiv ℝ (cutoffPow 1 k u)) r μ ≤ eLpNorm (fderiv ℝ u) r μ + ε k := by
    rcases hrq.eq_or_lt with rfl | hrq_lt
    · refine ⟨fun k ↦ ENNReal.ofReal (B₁ / ((k : ℝ) + 1)) * eLpNorm u r μ, ?_, fun k ↦
        (hstep k).trans (add_le_add_right (mul_le_mul_right
          (eLpNorm_mono (hu.continuous.aestronglyMeasurable.indicator (hAm k)) fun x ↦ by
            by_cases hx : x ∈ A k <;> simp [hx]) _) _)⟩
      have h1 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (B₁ / ((k : ℝ) + 1))) atTop (𝓝 0) := by
        simpa [Function.comp_def, div_eq_mul_inv] using
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp
            ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul B₁)
      simpa using ENNReal.Tendsto.mul_const h1 (Or.inr hmem.eLpNorm_ne_top)
    · have hr_pos : (0 : ℝ) < r := zero_lt_one.trans_le (mod_cast hr)
      have hq_pos : (0 : ℝ) < q := hr_pos.trans (mod_cast hrq_lt)
      have hdiff : 0 < (r : ℝ)⁻¹ - (q : ℝ)⁻¹ :=
        sub_pos.mpr ((inv_lt_inv₀ hq_pos hr_pos).mpr (mod_cast hrq_lt))
      let s : ℝ≥0 := ((r : ℝ)⁻¹ - (q : ℝ)⁻¹).toNNReal⁻¹
      have hs_inv : (s : ℝ)⁻¹ = (r : ℝ)⁻¹ - (q : ℝ)⁻¹ := by simp [s, Real.coe_toNNReal _ hdiff.le]
      have hs0 : s ≠ 0 := inv_ne_zero (Real.toNNReal_pos.mpr hdiff).ne'
      have htr : ENNReal.HolderTriple (q : ℝ≥0∞) (s : ℝ≥0∞) (r : ℝ≥0∞) := ⟨by
        symm; rw [← ENNReal.ofReal_coe_nnreal (p := r), ← ENNReal.ofReal_inv_of_pos hr_pos,
          show (r : ℝ)⁻¹ = (q : ℝ)⁻¹ + (s : ℝ)⁻¹ by rw [hs_inv]; ring,
          ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_inv_of_pos hq_pos,
          ENNReal.ofReal_inv_of_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs0)),
          ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]⟩
      let M : ℝ≥0∞ := ENNReal.ofReal (B₁ * (2 : ℝ) ^ ((finrank ℝ E : ℝ) * (s : ℝ)⁻¹)) *
        (μ (Metric.ball (0 : E) 1)) ^ (s : ℝ)⁻¹
      refine ⟨fun k ↦ M * eLpNorm ((A k).indicator u) q μ, ?_, fun k ↦ ?_⟩
      · have hind : Tendsto (fun k : ℕ ↦ eLpNorm ((A k).indicator u) q μ) atTop (𝓝 0) := by
          simpa using TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (l := atTop) (C := 1)
            (g := (0 : E → F)) (q := (q : ℝ≥0∞)) ENNReal.coe_ne_top
            (Eventually.of_forall fun k ↦ hu.continuous.aestronglyMeasurable.indicator (hAm k)) hmem
            (Eventually.of_forall fun k ↦ Eventually.of_forall fun x ↦ by
              simp only [Pi.zero_apply, sub_zero, ENNReal.coe_one, one_mul]
              by_cases hx : x ∈ A k <;> simp [hx])
            (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' <| by
              filter_upwards [eventually_gt_atTop (Nat.floor ‖x‖)] with k hk
              have : (Nat.floor ‖x‖ : ℝ) + 1 ≤ k := by exact_mod_cast hk
              have hxlt : ‖x‖ < (k : ℝ) + 1 := by linarith [Nat.lt_floor_add_one ‖x‖]
              simp [Set.indicator_of_notMem fun h : x ∈ A k ↦
                not_lt_of_ge (by simpa [Metric.mem_ball] using h.2) hxlt])
        simpa using ENNReal.Tendsto.const_mul hind (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_ball_lt_top.ne)))
      · refine (hstep k).trans (add_le_add_right ?_ _)
        set R : ℝ := (k : ℝ) + 1; have hR1 : 1 ≤ R := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hR0 : 0 < R := zero_lt_one.trans_le hR1
        have hm : AEStronglyMeasurable ((A k).indicator u) μ :=
          hu.continuous.aestronglyMeasurable.indicator (hAm k)
        have hhold : eLpNorm ((A k).indicator u) r μ ≤
            eLpNorm ((A k).indicator u) q μ * μ (A k) ^ (s : ℝ)⁻¹ := by
          rw [← eLpNorm_eNorm _ hm, show (fun x ↦ ‖(A k).indicator u x‖ₑ) =
            (fun x ↦ ‖(A k).indicator u x‖ₑ) * (A k).indicator (fun _ ↦ (1 : ℝ≥0∞)) by
              ext x; by_cases hx : x ∈ A k <;> simp [hx]]
          refine (eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal (p := (q : ℝ≥0∞)) (q := (s : ℝ≥0∞))
            hm.eNorm.aestronglyMeasurable
            (aestronglyMeasurable_const.indicator (hAm k))).trans_eq ?_
          rw [eLpNorm_eNorm _ hm, eLpNorm_indicator_const (hAm k).nullMeasurableSet
            (ENNReal.coe_ne_zero.mpr hs0) ENNReal.coe_ne_top]; simp
        have hvol : μ (A k) ^ (s : ℝ)⁻¹ ≤
            ENNReal.ofReal ((2 * R) ^ ((finrank ℝ E : ℝ) * (s : ℝ)⁻¹)) *
              μ (Metric.ball (0 : E) 1) ^ (s : ℝ)⁻¹ := by
          have hsub : μ (A k) ≤ μ (Metric.closedBall (0 : E) (2 * R)) :=
            measure_mono Set.sdiff_subset
          rw [Measure.addHaar_closedBall μ 0 (by positivity)] at hsub
          refine (ENNReal.rpow_le_rpow hsub (by positivity)).trans_eq ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (pow_nonneg (by positivity) _) (by positivity),
            ← Real.rpow_natCast (2 * R) (finrank ℝ E), ← Real.rpow_mul (by positivity)]
        have hfac : ENNReal.ofReal (B₁ / R) * μ (A k) ^ (s : ℝ)⁻¹ ≤ M := by
          refine (mul_le_mul_right hvol _).trans ?_
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          rw [Real.mul_rpow zero_le_two hR0.le,
            show B₁ / R * (2 ^ ((finrank ℝ E : ℝ) * (s : ℝ)⁻¹) *
              R ^ ((finrank ℝ E : ℝ) * (s : ℝ)⁻¹)) = B₁ * 2 ^ ((finrank ℝ E : ℝ) * (s : ℝ)⁻¹) *
              (R ^ ((finrank ℝ E : ℝ) * (s : ℝ)⁻¹) * R⁻¹) by ring]
          refine mul_le_of_le_one_right (by positivity) ?_
          rw [← Real.rpow_neg_one R, ← Real.rpow_add hR0]
          exact Real.rpow_le_one_of_one_le_of_nonpos hR1 (by rw [hs_inv]; linarith)
        exact ((mul_le_mul_right hhold _).trans_eq (by ring)).trans (mul_le_mul_left hfac _)
  obtain ⟨ε, hε, hderiv⟩ := hderiv_ex
  have hlim : Tendsto (fun k : ℕ ↦ C_pre * (eLpNorm (fderiv ℝ u) r μ + ε k) ^ θ) atTop
      (𝓝 (C_pre * eLpNorm (fderiv ℝ u) r μ ^ θ)) :=
    ENNReal.Tendsto.const_mul
      ((ENNReal.continuous_rpow_const (y := θ)).continuousAt.tendsto.comp
        (by simpa using (tendsto_const_nhds (x := eLpNorm (fderiv ℝ u) r μ)).add hε)) (Or.inr hC_nt)
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun k ↦ (cutoffPow_props μ hu le_rfl k).1.continuous.aestronglyMeasurable) u
    hu.continuous.aestronglyMeasurable (.of_forall fun x ↦ tendsto_cutoffPow u x)).trans ?_
  exact (liminf_le_liminf (.of_forall fun k ↦
    (hcpt _ (cutoffPow_props μ hu le_rfl k).1 (cutoffPow_props μ hu le_rfl k).2.1
      ((cutoffPow_props μ hu le_rfl k).2.2 q)).trans
    (mul_le_mul_right (ENNReal.rpow_le_rpow (hderiv k) hθ0) _))).trans_eq hlim.liminf_eq

/-- **Cutoff-power Young absorption**: if `0 < q < r < s`, `u ∈ C¹(E; F)` satisfies `MemLp u q μ`
and `eLpNorm (fderiv ℝ u) r μ ≠ ∞`, and compactly supported `C¹` maps `g` with
`eLpNorm g q μ ≤ eLpNorm u q μ` obey both a target `L^p` bound with exponent `θ ≥ 0` and an
auxiliary `L^s` bound with exponent `θs ∈ (0, 1]`, then `u` satisfies the same `L^p` bound. -/
theorem eLpNorm_le_of_hasCompactSupport_cutoff_young [IsFiniteMeasureOnCompacts μ]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {C_pre C_s : ℝ≥0∞}
    (hC_nt : C_pre ≠ ∞) (hCs_nt : C_s ≠ ∞) {θ θs : ℝ} (hθ0 : 0 ≤ θ) (hθs0 : 0 < θs)
    (hθs1 : θs ≤ 1) {p q r s : ℝ≥0} (hr : 1 ≤ r) (hq : 0 < q) (hqr : q < r) (hrs : r < s)
    {u : E → F} (hu : ContDiff ℝ 1 u) (hmem : MemLp u q μ)
    (hdu_nt : eLpNorm (fderiv ℝ u) r μ ≠ ∞)
    (hcpt_p : ∀ g : E → F, ContDiff ℝ 1 g → HasCompactSupport g → eLpNorm g q μ ≤ eLpNorm u q μ →
      eLpNorm g p μ ≤ C_pre * eLpNorm (fderiv ℝ g) r μ ^ θ)
    (hcpt_s : ∀ g : E → F, ContDiff ℝ 1 g → HasCompactSupport g → eLpNorm g q μ ≤ eLpNorm u q μ →
      eLpNorm g s μ ≤ C_s * eLpNorm (fderiv ℝ g) r μ ^ θs) :
    eLpNorm u p μ ≤ C_pre * eLpNorm (fderiv ℝ u) r μ ^ θ := by
  obtain ⟨B₁, hB₁0, hB₁⟩ := exists_fderiv_stdBump_bound E
  obtain ⟨θ₀, m, hθ₀0, hθ₀1, hrel, hm, hmθ⟩ := cutoff_pow_young_params hq hqr hrs
  set α : ℝ := θs * θ₀
  have hα0 : 0 < α := mul_pos hθs0 hθ₀0
  have hα1 : α < 1 := by nlinarith
  set D : ℝ≥0∞ := ENNReal.ofReal ((m : ℝ) * B₁) * eLpNorm u q μ ^ (1 - θ₀) * C_s ^ θ₀
  have hD_nt : D ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hθ₀1.le) hmem.eLpNorm_ne_top))
    (ENNReal.rpow_ne_top_of_nonneg hθ₀0.le hCs_nt)
  exact eLpNorm_le_of_cutoffPow_young μ hC_nt hdu_nt hD_nt hθ0 hα0 hα1 hm hu (p := p)
    (X := fun k ↦ eLpNorm (fderiv ℝ (cutoffPow m k u)) r μ)
    (fun k ↦ (((cutoffPow_props μ hu hm k).1.continuous_fderiv
      one_ne_zero).memLp_of_hasCompactSupport
        ((cutoffPow_props μ hu hm k).2.1.fderiv (𝕜 := ℝ))).eLpNorm_ne_top)
    (fun k ↦ by
      have hp := cutoffPow_props μ hu hm k
      have hs_le := hcpt_s _ hp.1 hp.2.1 (hp.2.2 q)
      refine ((eLpNorm_fderiv_cutoffPow_le μ hu hr hq (hq.trans (hqr.trans hrs)) hθ₀0 hθ₀1 hrel
        hm hmθ hB₁0 hB₁ k).trans (add_le_add_right
          (mul_le_mul_right (ENNReal.rpow_le_rpow hs_le hθ₀0.le) _) _)).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ hθ₀0.le, ← ENNReal.rpow_mul]; dsimp [D, α]; ring)
    (fun k ↦ hcpt_p _ (cutoffPow_props μ hu hm k).1 (cutoffPow_props μ hu hm k).2.1
      ((cutoffPow_props μ hu hm k).2.2 q))

/-! ### Whole-space Sobolev embeddings under `MemLp u q μ` (`0 < q ≤ r*`) -/

private lemma eLpNorm_le_mul_eLpNorm_fderiv_of_forall_hasCompactSupport_of_memLp_le
    [μ.IsAddHaarMeasure] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {C : ℝ≥0}
    (hCpos : 0 < C) {q r r' : ℝ≥0} (hr : 1 ≤ r) (hnr : (r : ℝ) < finrank ℝ E)
    (hr' : (r' : ℝ)⁻¹ = (r : ℝ)⁻¹ - (finrank ℝ E : ℝ)⁻¹) (hq : 0 < q) (hqr' : q ≤ r')
    (hcpt : ∀ g : E → F, ContDiff ℝ 1 g → HasCompactSupport g →
      eLpNorm g r' μ ≤ C * eLpNorm (fderiv ℝ g) r μ)
    {u : E → F} (hu : ContDiff ℝ 1 u) (hmem : MemLp u q μ) :
    eLpNorm u r' μ ≤ C * eLpNorm (fderiv ℝ u) r μ := by
  rcases eq_or_ne (eLpNorm (fderiv ℝ u) r μ) ∞ with htop | htop
  · rw [htop, ENNReal.mul_top (by exact_mod_cast hCpos.ne')]; exact le_top
  have hr_pos : (0 : ℝ) < r := zero_lt_one.trans_le (mod_cast hr)
  have hn_pos : (0 : ℝ) < finrank ℝ E := hr_pos.trans hnr
  have hr'_pos : (0 : ℝ) < r' :=
    inv_pos.mp (by rw [hr', sub_pos, inv_lt_inv₀ hn_pos hr_pos]; exact hnr)
  have hr_lt_r' : r < r' := by
    exact_mod_cast (inv_lt_inv₀ hr'_pos hr_pos).mp (by rw [hr']; linarith [inv_pos.mpr hn_pos])
  rcases le_or_gt r q with hrq | hqr
  · have hexp : (finrank ℝ E : ℝ) * ((r : ℝ)⁻¹ - (q : ℝ)⁻¹) ≤ 1 := by
      have h1 : (r' : ℝ)⁻¹ ≤ (q : ℝ)⁻¹ :=
        (inv_le_inv₀ hr'_pos (NNReal.coe_pos.mpr hq)).mpr (NNReal.coe_le_coe.mpr hqr')
      exact (mul_le_mul_of_nonneg_left (by linarith [hr', h1]) hn_pos.le).trans_eq
        (mul_inv_cancel₀ hn_pos.ne')
    simpa using eLpNorm_le_of_hasCompactSupport_cutoff_annulus μ (C_pre := (C : ℝ≥0∞))
      ENNReal.coe_ne_top zero_le_one hr hrq hexp hu hmem fun g hg hgc _ ↦ by
        simpa using hcpt g hg hgc
  · simpa using eLpNorm_le_of_hasCompactSupport_cutoff_young μ (C_pre := (C : ℝ≥0∞))
      (C_s := (C : ℝ≥0∞)) ENNReal.coe_ne_top ENNReal.coe_ne_top zero_le_one zero_lt_one le_rfl
      hr hq hqr hr_lt_r' hu hmem htop
      (fun g hg hgc _ ↦ by simpa using hcpt g hg hgc)
      (fun g hg hgc _ ↦ by simpa using hcpt g hg hgc)

variable [μ.IsAddHaarMeasure]

/-- **Whole-space Gagliardo--Nirenberg--Sobolev inequality under `MemLp u q μ` (`0 < q ≤ r*`)**
for Hilbert codomain `F'`, eliminating any `MemLp u r μ` assumption. -/
theorem eLpNorm_le_eLpNorm_fderiv_of_eq_inner_of_memLp_le
    {F' : Type*} [NormedAddCommGroup F'] [InnerProductSpace ℝ F']
    {u : E → F'} (hu : ContDiff ℝ 1 u) {q r r' : ℝ≥0} (hmem : MemLp u q μ)
    (hr : 1 ≤ r) (hnr : (r : ℝ) < finrank ℝ E)
    (hr' : (r' : ℝ)⁻¹ = (r : ℝ)⁻¹ - (finrank ℝ E : ℝ)⁻¹) (hq : 0 < q) (hqr' : q ≤ r') :
    eLpNorm u r' μ ≤ eLpNormLESNormFDerivOfEqInnerConst μ r * eLpNorm (fderiv ℝ u) r μ := by
  have hn : 0 < finrank ℝ E := Nat.cast_pos.mp ((zero_lt_one.trans_le (mod_cast hr)).trans hnr)
  exact eLpNorm_le_mul_eLpNorm_fderiv_of_forall_hasCompactSupport_of_memLp_le μ
    (eLpNormLESNormFDerivOfEqInnerConst_pos μ hr hnr) hr hnr hr' hq hqr'
    (fun _ hg hgc ↦ eLpNorm_le_eLpNorm_fderiv_of_eq_inner μ hg hgc hr hn hr') hu hmem

/-- **Whole-space Gagliardo--Nirenberg--Sobolev inequality under `MemLp u q μ` (`0 < q ≤ r*`)**
for any finite-dimensional real normed codomain `F`. -/
theorem eLpNorm_le_eLpNorm_fderiv_of_eq_of_memLp_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {u : E → F} (hu : ContDiff ℝ 1 u) {q r r' : ℝ≥0} (hmem : MemLp u q μ)
    (hr : 1 ≤ r) (hnr : (r : ℝ) < finrank ℝ E)
    (hr' : (r' : ℝ)⁻¹ = (r : ℝ)⁻¹ - (finrank ℝ E : ℝ)⁻¹) (hq : 0 < q) (hqr' : q ≤ r') :
    eLpNorm u r' μ ≤ SNormLESNormFDerivOfEqConst F μ r * eLpNorm (fderiv ℝ u) r μ := by
  rcases subsingleton_or_nontrivial F with hF | hF
  · rw [show u = 0 from funext fun x ↦ Subsingleton.elim (u x) 0, eLpNorm_zero]; exact zero_le
  · have hn : 0 < finrank ℝ E := Nat.cast_pos.mp ((zero_lt_one.trans_le (mod_cast hr)).trans hnr)
    exact eLpNorm_le_mul_eLpNorm_fderiv_of_forall_hasCompactSupport_of_memLp_le μ
      (sNormLESNormFDerivOfEqConst_pos μ hr hnr) hr hnr hr' hq hqr'
      (fun _ hg hgc ↦ eLpNorm_le_eLpNorm_fderiv_of_eq μ hg hgc hr hn hr') hu hmem

end CutoffApproximation
end MeasureTheory
