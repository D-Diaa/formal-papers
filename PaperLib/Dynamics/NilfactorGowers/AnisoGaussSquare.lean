module

public import PaperLib.Dynamics.NilfactorGowers.AnisoGaussCZ

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Integral.Marcinkiewicz.General

/-!
# Full $L^p$ ($1 < p < \infty$) Anisotropic Gaussian–Dyadic Square Function Estimate

This module establishes the full $L^p(\mathbb{R}^d)$ ($1 < p < \infty$) boundedness of the
anisotropic Gaussian–dyadic square function
$$S_{\mathrm{GD}} f(x) = \left(\sum_{k=0}^\infty |G_k f(x) - E_k f(x)|^2\right)^{1/2}$$
via two steps:
1. **Marcinkiewicz interpolation ($1 < p \le 2$):** Interpolating between the weak-type $(1, 1)$
   bounds of `AnisoGaussCZ` and the strong-type $(2, 2)$ bounds of `AnisoGaussL2` gives strong
   $(p, p)$ bounds for both `anisoGaussDyadicSq` and the Rademacher-signed operator
   `signedGaussDyadicOp d K ε` (uniformly in `K` and `|ε k| ≤ 1`).
2. **Duality and Rademacher–Jensen ($2 < p < \infty$):** Self-adjointness of `signedGaussDyadicOp`
   (from `integral_anisoGaussAvgZ_mul` and `integral_anisoDyadicAvg_mul` in `AnisoGaussKernel`)
   transfers the uniform $L^q$ bound ($1/p + 1/q = 1$, $1 < q < 2$) to a uniform $L^p$ bound on
   `signedGaussDyadicOp d K ε`. Averaging over Rademacher signs $\sigma \in \{-1, +1\}^{K+1}$
   with orthogonality and Jensen's inequality for $u \mapsto u^{p/2}$ ($p/2 \ge 1$), then letting
   $K \to \infty$ by monotone convergence, yields the $L^p$ bound on `anisoGaussDyadicSq`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators Topology

namespace MeasureTheory.ContinuousPolyVar

/-! ### 1. Marcinkiewicz Interpolation ($1 < p \le 2$) -/

section Interpolation

private lemma ennreal_le_of_mul_le_mul_left_sq {a b c : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ⊤)
    (h : a * b ≤ a * c) : b ≤ c := by
  calc b = a⁻¹ * (a * b) := by rw [← mul_assoc, ENNReal.inv_mul_cancel ha0 hat, one_mul]
    _ ≤ a⁻¹ * (a * c) := mul_le_mul_right h _
    _ = c := by rw [← mul_assoc, ENNReal.inv_mul_cancel ha0 hat, one_mul]

/-- Truncation split `f = f₁ + f₂` at height `t > 0` with `f₁ ∈ L¹` and `f₂ ∈ L²`. -/
private lemma exists_truncation_split {d : ℕ} {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    {f : (Fin d → ℝ) → ℂ} (hf : Measurable f)
    (hfLp : MemLp f (ENNReal.ofReal p) volume) {t : ℝ} (ht : 0 < t) :
    ∃ (f₁ f₂ : (Fin d → ℝ) → ℂ),
      Measurable f₁ ∧ Measurable f₂ ∧
      Integrable f₁ volume ∧ MemLp f₂ 2 volume ∧
      (∀ x, f x = f₁ x + f₂ x) ∧
      (∫⁻ x, ‖f₁ x‖ₑ = ∫⁻ x in {x | ENNReal.ofReal (1 * t) < ‖f x‖ₑ}, ‖f x‖ₑ ^ (1 : ℝ)) ∧
      (∫⁻ x, ‖f₂ x‖ₑ ^ (2 : ℝ) =
        ∫⁻ x in {x | ‖f x‖ₑ ≤ ENNReal.ofReal (1 * t)}, ‖f x‖ₑ ^ (2 : ℝ)) := by
  have hp0 : 0 < p := by linarith
  let S : Set (Fin d → ℝ) := {x | ENNReal.ofReal t < ‖f x‖ₑ}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hf.eNorm
  let f₁ : (Fin d → ℝ) → ℂ := S.indicator f
  let f₂ : (Fin d → ℝ) → ℂ := Sᶜ.indicator f
  have hf₁_meas : Measurable f₁ := hf.indicator hS
  have hf₂_meas : Measurable f₂ := hf.indicator hS.compl
  have hfLp_lt : ∫⁻ x, ‖f x‖ₑ ^ p < ⊤ := by
    have hlt := hfLp.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le] at hlt
    exact (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hp0)).mp hlt
  have hf₁_norm : ∫⁻ x, ‖f₁ x‖ₑ =
      ∫⁻ x in {x | ENNReal.ofReal (1 * t) < ‖f x‖ₑ}, ‖f x‖ₑ ^ (1 : ℝ) := by
    simp only [one_mul, ENNReal.rpow_one]
    rw [← lintegral_indicator hS]
    exact lintegral_congr fun x ↦ by by_cases hx : x ∈ S <;> simp [f₁, hx]
  have hf₂_norm : ∫⁻ x, ‖f₂ x‖ₑ ^ (2 : ℝ) =
      ∫⁻ x in {x | ‖f x‖ₑ ≤ ENNReal.ofReal (1 * t)}, ‖f x‖ₑ ^ (2 : ℝ) := by
    have hSc : Sᶜ = {x | ‖f x‖ₑ ≤ ENNReal.ofReal (1 * t)} := by ext x; simp [S]
    rw [← hSc, ← lintegral_indicator hS.compl]
    exact lintegral_congr fun x ↦ by
      by_cases hx : x ∈ Sᶜ
      · simp [f₂, hx]
      · simp [f₂, hx, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hf₁_int : Integrable f₁ volume := by
    refine ⟨hf₁_meas.aestronglyMeasurable, ?_⟩
    have hle : ∫⁻ x, ‖f₁ x‖ₑ ≤ ENNReal.ofReal (t ^ (1 - p)) * ∫⁻ x, ‖f x‖ₑ ^ p := by
      calc ∫⁻ x, ‖f₁ x‖ₑ
          = ∫⁻ x in S, ‖f x‖ₑ := by simpa only [one_mul, ENNReal.rpow_one] using hf₁_norm
        _ ≤ ∫⁻ x in S, ENNReal.ofReal (t ^ (1 - p)) * ‖f x‖ₑ ^ p := by
            refine setLIntegral_mono' hS fun x hx ↦ ?_
            have htx : ENNReal.ofReal t ≤ ‖f x‖ₑ := hx.le
            have hp1' : 0 < p - 1 := by linarith
            calc ‖f x‖ₑ = ‖f x‖ₑ ^ (1 - p) * ‖f x‖ₑ ^ p := by
                  rw [← ENNReal.rpow_add_of_add_pos eNorm_ne_top (1 - p) p (by linarith)]; simp
              _ ≤ ENNReal.ofReal t ^ (1 - p) * ‖f x‖ₑ ^ p := by
                  refine mul_le_mul_left ?_ _
                  rw [show (1 : ℝ) - p = -(p - 1) by ring, ENNReal.rpow_neg, ENNReal.rpow_neg]
                  exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow htx hp1'.le)
              _ = ENNReal.ofReal (t ^ (1 - p)) * ‖f x‖ₑ ^ p := by
                  rw [ENNReal.ofReal_rpow_of_pos ht]
        _ = ENNReal.ofReal (t ^ (1 - p)) * ∫⁻ x in S, ‖f x‖ₑ ^ p :=
            lintegral_const_mul _ (hf.eNorm.pow_const p)
        _ ≤ ENNReal.ofReal (t ^ (1 - p)) * ∫⁻ x, ‖f x‖ₑ ^ p :=
            mul_le_mul_right (setLIntegral_le_lintegral _ _) _
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfLp_lt)
  have hf₂_l2 : ∫⁻ x, ‖f₂ x‖ₑ ^ (2 : ℝ) < ⊤ := by
    have hle : ∫⁻ x, ‖f₂ x‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (t ^ (2 - p)) * ∫⁻ x, ‖f x‖ₑ ^ p := by
      have hSc : Sᶜ = {x | ‖f x‖ₑ ≤ ENNReal.ofReal (1 * t)} := by ext x; simp [S]
      calc ∫⁻ x, ‖f₂ x‖ₑ ^ (2 : ℝ)
          = ∫⁻ x in Sᶜ, ‖f x‖ₑ ^ (2 : ℝ) := by rw [hf₂_norm, hSc]
        _ ≤ ∫⁻ x in Sᶜ, ENNReal.ofReal (t ^ (2 - p)) * ‖f x‖ₑ ^ p := by
            refine setLIntegral_mono' hS.compl fun x hx ↦ ?_
            have hxt : ‖f x‖ₑ ≤ ENNReal.ofReal t := not_lt.mp hx
            calc ‖f x‖ₑ ^ (2 : ℝ) = ‖f x‖ₑ ^ (2 - p) * ‖f x‖ₑ ^ p := by
                  rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) hp0.le]; ring_nf
              _ ≤ ENNReal.ofReal t ^ (2 - p) * ‖f x‖ₑ ^ p :=
                  mul_le_mul_left (ENNReal.rpow_le_rpow hxt (by linarith)) _
              _ = ENNReal.ofReal (t ^ (2 - p)) * ‖f x‖ₑ ^ p := by
                  rw [ENNReal.ofReal_rpow_of_pos ht]
        _ = ENNReal.ofReal (t ^ (2 - p)) * ∫⁻ x in Sᶜ, ‖f x‖ₑ ^ p :=
            lintegral_const_mul _ (hf.eNorm.pow_const p)
        _ ≤ ENNReal.ofReal (t ^ (2 - p)) * ∫⁻ x, ‖f x‖ₑ ^ p :=
            mul_le_mul_right (setLIntegral_le_lintegral _ _) _
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfLp_lt)
  have hf₂_mem2 : MemLp f₂ 2 volume := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hf₂_meas.aestronglyMeasurable]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hf₂_l2.ne
  exact ⟨f₁, f₂, hf₁_meas, hf₂_meas, hf₁_int, hf₂_mem2,
    fun x ↦ by by_cases hx : x ∈ S <;> simp [f₁, f₂, hx], hf₁_norm, hf₂_norm⟩

/-- Abstract Marcinkiewicz interpolation ($1 < p < 2$) from weak $(1, 1)$ + strong $(2, 2)$ +
subadditivity on $L^1 + L^2$. -/
private lemma lintegral_rpow_le_of_weak1_strong2 {d : ℕ} {p C1 C2 : ℝ}
    (hp1 : 1 < p) (hp_lt2 : p < 2) (hC1_pos : 0 < C1) (hC2_pos : 0 < C2)
    (U : ((Fin d → ℝ) → ℂ) → (Fin d → ℝ) → ℝ≥0∞)
    (hU_meas : ∀ u, Measurable u → Measurable (U u))
    (hU_add : ∀ u₁ u₂, Measurable u₁ → Measurable u₂ → Integrable u₁ volume → MemLp u₂ 2 volume →
      ∀ x, U (fun y ↦ u₁ y + u₂ y) x ≤ U u₁ x + U u₂ x)
    (hU_w1 : ∀ u, Measurable u → Integrable u volume → ∀ {t : ℝ}, 0 < t →
      ENNReal.ofReal t * volume {x | ENNReal.ofReal t < U u x} ≤
        ENNReal.ofReal C1 * ∫⁻ x, ‖u x‖ₑ)
    (hU_l2 : ∀ u, Measurable u → MemLp u 2 volume →
      ∫⁻ x, U u x ^ (2 : ℝ) ≤ ENNReal.ofReal C2 * ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ))
    {f : (Fin d → ℝ) → ℂ} (hf : Measurable f) (hfLp : MemLp f (ENNReal.ofReal p) volume) :
    ∫⁻ x : Fin d → ℝ, U f x ^ p ≤
      ENNReal.ofReal (p / (p - 1) * (2 * C1) + p / (2 - p) * (4 * C2)) *
        ∫⁻ x : Fin d → ℝ, ‖f x‖ₑ ^ p := by
  let A₀ : ℝ := 2 * C1
  let A₁ : ℝ := 4 * C2
  have hsplit : ∀ t : ℝ, 0 < t →
      volume {x | ENNReal.ofReal t < U f x} ≤
        ENNReal.ofReal A₀ * ENNReal.ofReal (t ^ (-(1 : ℝ))) *
          (∫⁻ x in {x | ENNReal.ofReal (1 * t) < ‖f x‖ₑ}, ‖f x‖ₑ ^ (1 : ℝ)) +
        ENNReal.ofReal A₁ * ENNReal.ofReal (t ^ (-(2 : ℝ))) *
          ∫⁻ x in {x | ‖f x‖ₑ ≤ ENNReal.ofReal (1 * t)}, ‖f x‖ₑ ^ (2 : ℝ) := by
    intro t ht
    obtain ⟨f₁, f₂, hf₁, hf₂, hf₁_int, hf₂_mem2, hf_eq, hf₁_norm, hf₂_norm⟩ :=
      exists_truncation_split hp1 hp_lt2 hf hfLp ht
    have hsub : {x | ENNReal.ofReal t < U f x} ⊆
        {x | ENNReal.ofReal (t / 2) < U f₁ x} ∪ {x | ENNReal.ofReal (t / 2) < U f₂ x} := by
      intro x hx
      by_contra hno
      have h1 : U f₁ x ≤ ENNReal.ofReal (t / 2) := not_lt.mp fun h ↦ hno (Or.inl h)
      have h2 : U f₂ x ≤ ENNReal.ofReal (t / 2) := not_lt.mp fun h ↦ hno (Or.inr h)
      have htri := hU_add f₁ f₂ hf₁ hf₂ hf₁_int hf₂_mem2 x
      rw [show (fun y ↦ f₁ y + f₂ y) = f from (funext hf_eq).symm] at htri
      have hle : U f x ≤ ENNReal.ofReal t :=
        htri.trans ((add_le_add h1 h2).trans_eq (by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring))
      exact (not_le_of_gt hx) hle
    have hw1 : volume {x | ENNReal.ofReal (t / 2) < U f₁ x} ≤
        ENNReal.ofReal A₀ * ENNReal.ofReal (t ^ (-(1 : ℝ))) *
          ∫⁻ x in {x | ENNReal.ofReal (1 * t) < ‖f x‖ₑ}, ‖f x‖ₑ ^ (1 : ℝ) := by
      have h1 := hU_w1 f₁ hf₁ hf₁_int (half_pos ht)
      rw [hf₁_norm] at h1
      have hmul : ENNReal.ofReal (t / 2) * volume {x | ENNReal.ofReal (t / 2) < U f₁ x} ≤
          ENNReal.ofReal (t / 2) * (ENNReal.ofReal A₀ * ENNReal.ofReal (t ^ (-(1 : ℝ))) *
            ∫⁻ x in {x | ENNReal.ofReal (1 * t) < ‖f x‖ₑ}, ‖f x‖ₑ ^ (1 : ℝ)) := by
        refine h1.trans_eq ?_
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2; dsimp [A₀]; rw [Real.rpow_neg_one]; field_simp [ht.ne']
      exact ennreal_le_of_mul_le_mul_left_sq (ENNReal.ofReal_pos.mpr (half_pos ht)).ne'
        ENNReal.ofReal_ne_top hmul
    have hw2 : volume {x | ENNReal.ofReal (t / 2) < U f₂ x} ≤
        ENNReal.ofReal A₁ * ENNReal.ofReal (t ^ (-(2 : ℝ))) *
          ∫⁻ x in {x | ‖f x‖ₑ ≤ ENNReal.ofReal (1 * t)}, ‖f x‖ₑ ^ (2 : ℝ) := by
      have hcheb : ENNReal.ofReal ((t / 2) ^ (2 : ℝ)) *
            volume {x | ENNReal.ofReal (t / 2) < U f₂ x} ≤ ∫⁻ x, U f₂ x ^ (2 : ℝ) := by
        have h := mul_meas_ge_le_lintegral₀ (μ := volume)
          ((hU_meas f₂ hf₂).pow_const (2 : ℝ)).aemeasurable (ENNReal.ofReal ((t / 2) ^ (2 : ℝ)))
        refine (mul_le_mul_right (measure_mono fun x hx ↦ ?_) _).trans h
        change ENNReal.ofReal ((t / 2) ^ (2 : ℝ)) ≤ U f₂ x ^ (2 : ℝ)
        rw [← ENNReal.ofReal_rpow_of_pos (half_pos ht)]
        exact ENNReal.rpow_le_rpow (le_of_lt hx) (by norm_num)
      have hl2 := hU_l2 f₂ hf₂ hf₂_mem2
      rw [hf₂_norm] at hl2
      have hmul : ENNReal.ofReal ((t / 2) ^ (2 : ℝ)) *
            volume {x | ENNReal.ofReal (t / 2) < U f₂ x} ≤
          ENNReal.ofReal ((t / 2) ^ (2 : ℝ)) *
            (ENNReal.ofReal A₁ * ENNReal.ofReal (t ^ (-(2 : ℝ))) *
              ∫⁻ x in {x | ‖f x‖ₑ ≤ ENNReal.ofReal (1 * t)}, ‖f x‖ₑ ^ (2 : ℝ)) := by
        refine (hcheb.trans hl2).trans_eq ?_
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2; dsimp [A₁]; rw [Real.rpow_neg ht.le, Real.rpow_two, Real.rpow_two]
        field_simp [ht.ne']; ring
      exact ennreal_le_of_mul_le_mul_left_sq (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        ENNReal.ofReal_ne_top hmul
    exact ((measure_mono hsub).trans (measure_union_le _ _)).trans (add_le_add hw1 hw2)
  have hmarc := TauCeti.lintegral_rpow_le_of_meas_ofReal_lt_le
    (μ := volume) (ν := volume) (f := fun x ↦ ‖f x‖ₑ) (u := U f)
    (p₀ := 1) (p := p) (p₁ := 2) (c := 1)
    (A₀ := ENNReal.ofReal A₀) (A₁ := ENNReal.ofReal A₁)
    hf.eNorm.aemeasurable (hU_meas f hf).aemeasurable zero_lt_one hp1 hp_lt2 one_pos hsplit
  simp only [Real.one_rpow, mul_one] at hmarc
  refine hmarc.trans_eq ?_
  congr 1
  have : 0 < p / (p - 1) := div_pos (by linarith) (sub_pos.mpr hp1)
  have : 0 < p / (2 - p) := div_pos (by linarith) (sub_pos.mpr hp_lt2)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- Strong-type $(p, p)$ bound for `anisoGaussDyadicSq` in the range $1 < p \le 2$. -/
public theorem exists_lintegral_anisoGaussDyadicSq_rpow_le_of_le_two (d : ℕ) {p : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : (Fin d → ℝ) → ℂ}, Measurable f →
      MemLp f (ENNReal.ofReal p) volume →
        ∫⁻ x : Fin d → ℝ, anisoGaussDyadicSq d f x ^ p ≤
          ENNReal.ofReal C * ∫⁻ x : Fin d → ℝ, ‖f x‖ₑ ^ p := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, one_pos, fun {f} _ _ ↦ ?_⟩
    have h0 : ∀ x : Fin 0 → ℝ, anisoGaussDyadicSq 0 f x ^ p = 0 := fun x ↦ by
      rw [anisoGaussDyadicSq_def]
      simp_rw [anisoGaussAvg_sub_anisoDyadicAvg_zero_dim]
      simp [ENNReal.zero_rpow_of_pos (by linarith : 0 < p)]
    simp_rw [h0]; simp
  rcases eq_or_lt_of_le hp2 with rfl | hp_lt2
  · obtain ⟨C2, hC2_pos, hC2⟩ := exists_lintegral_anisoGaussDyadicSq_sq_le d
    refine ⟨C2, hC2_pos, fun {f} hf hf2 ↦ ?_⟩
    have hf2' : MemLp f 2 volume := by rwa [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact hC2 hf hf2'
  obtain ⟨C1, hC1_pos, hC1⟩ := exists_weakType_one_anisoGaussDyadicSq d hd
  obtain ⟨C2, hC2_pos, hC2⟩ := exists_lintegral_anisoGaussDyadicSq_sq_le d
  have hC_pos : 0 < p / (p - 1) * (2 * C1) + p / (2 - p) * (4 * C2) := by
    have : 0 < p / (p - 1) := div_pos (by linarith) (sub_pos.mpr hp1)
    have : 0 < p / (2 - p) := div_pos (by linarith) (sub_pos.mpr hp_lt2)
    positivity
  refine ⟨_, hC_pos, fun {f} hf hfLp ↦ lintegral_rpow_le_of_weak1_strong2 hp1 hp_lt2 hC1_pos hC2_pos
    (anisoGaussDyadicSq d)
    (fun _ hu ↦ measurable_anisoGaussDyadicSq d hu)
    (fun _ _ hu₁ hu₂ h1 h2 x ↦ anisoGaussDyadicSq_add_le_of_memLp le_rfl ENNReal.one_ne_top
      one_le_two ENNReal.ofNat_ne_top hu₁ hu₂ (memLp_one_iff_integrable.mpr h1) h2 x)
    (fun _ hu h1 _ ht ↦ hC1 hu h1 ht) (fun _ hu h2 ↦ hC2 hu h2) hf hfLp⟩

/-- Uniform strong-type $(p, p)$ bound for `signedGaussDyadicOp` in the range $1 < p \le 2$
(uniform in cutoff `K` and bounded signs `|ε k| ≤ 1`). -/
public theorem exists_lintegral_signedGaussDyadicOp_rpow_le_of_le_two (d : ℕ) {p : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℕ) (ε : Fin (K + 1) → ℝ), (∀ k, |ε k| ≤ 1) →
      ∀ {f : (Fin d → ℝ) → ℂ}, Measurable f → MemLp f (ENNReal.ofReal p) volume →
        ∫⁻ x : Fin d → ℝ, ‖signedGaussDyadicOp d K ε f x‖ₑ ^ p ≤
          ENNReal.ofReal C * ∫⁻ x : Fin d → ℝ, ‖f x‖ₑ ^ p := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, one_pos, fun K ε _ {f} _ _ ↦ ?_⟩
    have h0 : ∀ x : Fin 0 → ℝ, ‖signedGaussDyadicOp 0 K ε f x‖ₑ ^ p = 0 := fun x ↦ by
      rw [signedGaussDyadicOp_def]
      simp_rw [anisoGaussAvg_sub_anisoDyadicAvg_zero_dim]
      simp [ENNReal.zero_rpow_of_pos (by linarith : 0 < p)]
    simp_rw [h0]; simp
  rcases eq_or_lt_of_le hp2 with rfl | hp_lt2
  · obtain ⟨C2, hC2_pos, hC2⟩ := exists_lintegral_signedGaussDyadicOp_sq_le d
    refine ⟨C2, hC2_pos, fun K ε hε {f} hf hf2 ↦ ?_⟩
    have hf2' : MemLp f 2 volume := by rwa [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact hC2 K ε hε hf hf2'
  obtain ⟨C1, hC1_pos, hC1⟩ := exists_weakType_one_signedGaussDyadicOp d hd
  obtain ⟨C2, hC2_pos, hC2⟩ := exists_lintegral_signedGaussDyadicOp_sq_le d
  have hC_pos : 0 < p / (p - 1) * (2 * C1) + p / (2 - p) * (4 * C2) := by
    have : 0 < p / (p - 1) := div_pos (by linarith) (sub_pos.mpr hp1)
    have : 0 < p / (2 - p) := div_pos (by linarith) (sub_pos.mpr hp_lt2)
    positivity
  refine ⟨_, hC_pos, fun K ε hε {f} hf hfLp ↦
    lintegral_rpow_le_of_weak1_strong2 hp1 hp_lt2 hC1_pos hC2_pos
      (fun u x ↦ ‖signedGaussDyadicOp d K ε u x‖ₑ)
      (fun _ hu ↦ (measurable_signedGaussDyadicOp d K ε hu).eNorm)
      (fun u₁ u₂ hu₁ hu₂ h1 h2 x ↦ by
        have hadd : signedGaussDyadicOp d K ε (fun y ↦ u₁ y + u₂ y) x =
            signedGaussDyadicOp d K ε u₁ x + signedGaussDyadicOp d K ε u₂ x := by
          simp only [signedGaussDyadicOp_def, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hG := anisoGaussAvg_add_of_memLp (k := k.1) le_rfl ENNReal.one_ne_top one_le_two
            ENNReal.ofNat_ne_top hu₁ hu₂ (memLp_one_iff_integrable.mpr h1) h2 x
          have hE : anisoDyadicAvg d k.1 (fun y ↦ u₁ y + u₂ y) x =
              anisoDyadicAvg d k.1 u₁ x + anisoDyadicAvg d k.1 u₂ x :=
            anisoDyadicAvg_add (d := d) (k := k.1) (fun _ ↦ h1.integrableOn)
              (fun m ↦ integrableOn_anisoBox_of_memLp m one_le_two h2) x
          rw [hG, hE]; ring
        rw [hadd]; exact eNorm_add_le _ _)
      (fun _ hu h1 _ ht ↦ hC1 K ε hε hu h1 ht)
      (fun _ hu h2 ↦ hC2 K ε hε hu h2) hf hfLp⟩

end Interpolation

/-! ### 2. Self-Adjointness and $L^p$ Duality ($p > 2$) for `signedGaussDyadicOp` -/

section Duality

private lemma integrable_mul_of_memLp {d : ℕ} {p q : ℝ≥0∞}
    (hp1 : 1 < p) (hpt : p ≠ ⊤) (hq1 : 1 < q) (hqt : q ≠ ⊤) (hpq : p.HolderConjugate q)
    {u v : (Fin d → ℝ) → ℂ} (hu : Measurable u) (hv : Measurable v)
    (huLp : MemLp u p volume) (hvLq : MemLp v q volume) :
    Integrable (fun x : Fin d → ℝ ↦ u x * v x) volume := by
  let pr : ℝ := p.toReal
  let qr : ℝ := q.toReal
  have hpr1 : 1 < pr := by simpa [pr] using (ENNReal.toReal_strict_mono hpt hp1)
  have hqr1 : 1 < qr := by simpa [qr] using (ENNReal.toReal_strict_mono hqt hq1)
  have hconj : pr.HolderConjugate qr := by
    rw [Real.holderConjugate_iff]
    refine ⟨hpr1, ?_⟩
    have hinv := hpq.inv_add_inv_eq_one
    have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
    have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
    have h1 : (p⁻¹ + q⁻¹).toReal = (1 : ℝ≥0∞).toReal := congrArg ENNReal.toReal hinv
    rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hp0) (ENNReal.inv_ne_top.mpr hq0),
      ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one] at h1
    simpa [one_div, pr, qr] using h1
  have hu_lt : ∫⁻ x, ‖u x‖ₑ ^ pr < ⊤ := by
    have h := huLp.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans hp1).ne' hpt
      hu.aestronglyMeasurable] at h
    exact (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr (by linarith))).mp h
  have hv_lt : ∫⁻ x, ‖v x‖ₑ ^ qr < ⊤ := by
    have h := hvLq.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans hq1).ne' hqt
      hv.aestronglyMeasurable] at h
    exact (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr (by linarith))).mp h
  refine ⟨(hu.mul hv).aestronglyMeasurable, ?_⟩
  have hmul : (fun x ↦ ‖u x * v x‖ₑ) = fun x ↦ ‖u x‖ₑ * ‖v x‖ₑ := by ext x; exact eNorm_mul _ _
  rw [hasFiniteIntegral_iff_eNorm, hmul]
  exact (ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj hu.eNorm.aemeasurable
    hv.eNorm.aemeasurable).trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hu_lt.ne)
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hv_lt.ne))

/-- Self-adjointness of `signedGaussDyadicOp d K ε` in the $L^p$–$L^q$ pairing
($1 < p, q < \infty$ Hölder conjugate). -/
public theorem integral_signedGaussDyadicOp_mul {d K : ℕ} (ε : Fin (K + 1) → ℝ)
    {p q : ℝ≥0∞} (hp1 : 1 < p) (hpt : p ≠ ⊤) (hq1 : 1 < q) (hqt : q ≠ ⊤)
    (hpq : p.HolderConjugate q) {f g : (Fin d → ℝ) → ℂ} (hf : Measurable f) (hg : Measurable g)
    (hfLp : MemLp f p volume) (hgLq : MemLp g q volume) :
    ∫ x : Fin d → ℝ, signedGaussDyadicOp d K ε f x * g x =
      ∫ x : Fin d → ℝ, f x * signedGaussDyadicOp d K ε g x := by
  have hmem_f : ∀ k : Fin (K + 1),
      MemLp (fun x ↦ anisoGaussAvg d k.1 f x - anisoDyadicAvg d k.1 f x) p volume := fun k ↦
    memLp_gaussSubDyadic d k.1 hp1.le hpt hf hfLp
  have hmem_g : ∀ k : Fin (K + 1),
      MemLp (fun x ↦ anisoGaussAvg d k.1 g x - anisoDyadicAvg d k.1 g x) q volume := fun k ↦
    memLp_gaussSubDyadic d k.1 hq1.le hqt hg hgLq
  have hmeas_f : ∀ k : Fin (K + 1),
      Measurable (fun x ↦ anisoGaussAvg d k.1 f x - anisoDyadicAvg d k.1 f x) := fun k ↦
    (measurable_anisoGaussAvg d k.1 hf).sub (measurable_anisoDyadicAvg d k.1 f)
  have hmeas_g : ∀ k : Fin (K + 1),
      Measurable (fun x ↦ anisoGaussAvg d k.1 g x - anisoDyadicAvg d k.1 g x) := fun k ↦
    (measurable_anisoGaussAvg d k.1 hg).sub (measurable_anisoDyadicAvg d k.1 g)
  have hlhs_eq : (fun x ↦ signedGaussDyadicOp d K ε f x * g x) =
      fun x ↦ ∑ k : Fin (K + 1),
        (ε k : ℂ) * ((anisoGaussAvg d k.1 f x - anisoDyadicAvg d k.1 f x) * g x) := by
    ext x; rw [signedGaussDyadicOp_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrhs_eq : (fun x ↦ f x * signedGaussDyadicOp d K ε g x) =
      fun x ↦ ∑ k : Fin (K + 1),
        (ε k : ℂ) * (f x * (anisoGaussAvg d k.1 g x - anisoDyadicAvg d k.1 g x)) := by
    ext x; rw [signedGaussDyadicOp_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlhs_eq, hrhs_eq, integral_finsetSum _ (fun k _ ↦
      (integrable_mul_of_memLp hp1 hpt hq1 hqt hpq (hmeas_f k) hg (hmem_f k) hgLq).const_mul _),
    integral_finsetSum _ (fun k _ ↦
      (integrable_mul_of_memLp hp1 hpt hq1 hqt hpq hf (hmeas_g k) hfLp (hmem_g k)).const_mul _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, integral_const_mul]
  congr 1
  have hGf_mem : MemLp (anisoGaussAvg d k.1 f) p volume := by
    have hEq : anisoGaussAvg d k.1 f = anisoGaussAvgZ d (k.1 : ℤ) f :=
      funext (anisoGaussAvg_eq_anisoGaussAvgZ d k.1 f)
    rw [hEq, memLp_iff]
    exact (eLpNorm_anisoGaussAvgZ_le d (k.1 : ℤ) hp1.le hpt hf).trans_lt hfLp.eLpNorm_lt_top
  have hGg_mem : MemLp (anisoGaussAvg d k.1 g) q volume := by
    have hEq : anisoGaussAvg d k.1 g = anisoGaussAvgZ d (k.1 : ℤ) g :=
      funext (anisoGaussAvg_eq_anisoGaussAvgZ d k.1 g)
    rw [hEq, memLp_iff]
    exact (eLpNorm_anisoGaussAvgZ_le d (k.1 : ℤ) hq1.le hqt hg).trans_lt hgLq.eLpNorm_lt_top
  have hEf_mem : MemLp (anisoDyadicAvg d k.1 f) p volume :=
    memLp_anisoDyadicAvg d k.1 hp1.le hf hfLp
  have hEg_mem : MemLp (anisoDyadicAvg d k.1 g) q volume :=
    memLp_anisoDyadicAvg d k.1 hq1.le hg hgLq
  have hsub_l : (fun x ↦ (anisoGaussAvg d k.1 f x - anisoDyadicAvg d k.1 f x) * g x) =
      fun x ↦ anisoGaussAvg d k.1 f x * g x - anisoDyadicAvg d k.1 f x * g x := by
    ext x; ring
  have hsub_r : (fun x ↦ f x * (anisoGaussAvg d k.1 g x - anisoDyadicAvg d k.1 g x)) =
      fun x ↦ f x * anisoGaussAvg d k.1 g x - f x * anisoDyadicAvg d k.1 g x := by
    ext x; ring
  rw [hsub_l, hsub_r,
    integral_sub
      (integrable_mul_of_memLp hp1 hpt hq1 hqt hpq
        (measurable_anisoGaussAvg d k.1 hf) hg hGf_mem hgLq)
      (integrable_mul_of_memLp hp1 hpt hq1 hqt hpq
        (measurable_anisoDyadicAvg d k.1 f) hg hEf_mem hgLq),
    integral_sub
      (integrable_mul_of_memLp hp1 hpt hq1 hqt hpq
        hf (measurable_anisoGaussAvg d k.1 hg) hfLp hGg_mem)
      (integrable_mul_of_memLp hp1 hpt hq1 hqt hpq
        hf (measurable_anisoDyadicAvg d k.1 g) hfLp hEg_mem)]
  have hG_symm : ∫ x, anisoGaussAvg d k.1 f x * g x = ∫ x, f x * anisoGaussAvg d k.1 g x := by
    simp_rw [anisoGaussAvg_eq_anisoGaussAvgZ]
    exact integral_anisoGaussAvgZ_mul d (k.1 : ℤ) hpq hf hg hfLp hgLq
  have hE_symm : ∫ x, anisoDyadicAvg d k.1 f x * g x = ∫ x, f x * anisoDyadicAvg d k.1 g x :=
    integral_anisoDyadicAvg_mul d k.1 hpq hf hg hfLp hgLq
  rw [hG_symm, hE_symm]

/-- Uniform strong-type $(p, p)$ bound for `signedGaussDyadicOp` in the dual range $2 < p < \infty$,
obtained by duality from `exists_lintegral_signedGaussDyadicOp_rpow_le_of_le_two` for the
conjugate exponent $q = p / (p - 1) \in (1, 2)$. -/
public theorem exists_lintegral_signedGaussDyadicOp_rpow_le_of_gt_two (d : ℕ) {p : ℝ}
    (hp2 : 2 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℕ) (ε : Fin (K + 1) → ℝ), (∀ k, |ε k| ≤ 1) →
      ∀ {f : (Fin d → ℝ) → ℂ}, Measurable f → MemLp f (ENNReal.ofReal p) volume →
        ∫⁻ x : Fin d → ℝ, ‖signedGaussDyadicOp d K ε f x‖ₑ ^ p ≤
          ENNReal.ofReal C * ∫⁻ x : Fin d → ℝ, ‖f x‖ₑ ^ p := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  let q : ℝ := p / (p - 1)
  have hq1 : 1 < q := by dsimp [q]; rw [one_lt_div (sub_pos.mpr hp1)]; linarith
  have hq2 : q < 2 := by dsimp [q]; rw [div_lt_iff₀ (sub_pos.mpr hp1)]; linarith
  have hq0 : 0 < q := by linarith
  have hconj : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp1, ?_⟩
    dsimp [q]; field_simp [(sub_pos.mpr hp1).ne']; ring
  have hconj_e : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) := by
    refine ⟨?_⟩
    have h1 : (ENNReal.ofReal p)⁻¹ + (ENNReal.ofReal q)⁻¹ = ENNReal.ofReal (p⁻¹ + q⁻¹) := by
      rw [← ENNReal.ofReal_inv_of_pos hp0, ← ENNReal.ofReal_inv_of_pos hq0,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
    rw [h1, hconj.inv_add_inv_eq_one, ENNReal.ofReal_one, inv_one]
  have hp1_e : 1 < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_lt_ofReal_iff hp0 |>.mpr hp1
  have hq1_e : 1 < ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_lt_ofReal_iff hq0 |>.mpr hq1
  obtain ⟨Cq, hCq_pos, hCq⟩ :=
    exists_lintegral_signedGaussDyadicOp_rpow_le_of_le_two d hq1 hq2.le
  let Cp : ℝ := Cq ^ (p / q)
  have hCp_pos : 0 < Cp := Real.rpow_pos_of_pos hCq_pos _
  refine ⟨Cp, hCp_pos, fun K ε hε {f} hf hfLp ↦ ?_⟩
  let Tf : (Fin d → ℝ) → ℂ := signedGaussDyadicOp d K ε f
  have hTf_meas : Measurable Tf := measurable_signedGaussDyadicOp d K ε hf
  -- Monotone exhaustion `E n = [-n, n]^d ∩ {0 < ‖Tf x‖ ≤ n}` for `n : ℕ`.
  let E : ℕ → Set (Fin d → ℝ) := fun n ↦
    (Set.univ.pi fun _ : Fin d ↦ Set.Icc (-(n : ℝ)) (n : ℝ)) ∩
      {x | 0 < ‖Tf x‖ ∧ ‖Tf x‖ ≤ (n : ℝ)}
  have hE_meas : ∀ n : ℕ, MeasurableSet (E n) := fun n ↦
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).inter
      ((measurableSet_lt measurable_const hTf_meas.norm).inter
        (measurableSet_le hTf_meas.norm measurable_const))
  have hE_vol : ∀ n : ℕ, volume (E n) < ⊤ := fun n ↦ by
    have hsub : E n ⊆ Set.univ.pi fun _ : Fin d ↦ Set.Icc (-(n : ℝ)) (n : ℝ) :=
      Set.inter_subset_left
    refine (measure_mono hsub).trans_lt ?_
    rw [volume_pi_pi]
    exact ENNReal.prod_lt_top fun _ _ ↦ by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hE_mono : Monotone E := fun m n hmn x hx ↦ by
    have hmnr : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    exact ⟨fun j _ ↦ ⟨by linarith [(hx.1 j trivial).1], by linarith [(hx.1 j trivial).2]⟩,
      hx.2.1, hx.2.2.trans hmnr⟩
  have hbound_n : ∀ n : ℕ,
      ∫⁻ x in E n, ‖Tf x‖ₑ ^ p ≤ ENNReal.ofReal Cp * ∫⁻ x, ‖f x‖ₑ ^ p := by
    classical
    intro n
    let g : (Fin d → ℝ) → ℂ :=
      (E n).indicator fun x ↦ ((‖Tf x‖ ^ (p - 2) : ℝ) : ℂ) * starRingEnd ℂ (Tf x)
    have hg_meas : Measurable g :=
      ((Complex.continuous_ofReal.measurable.comp (hTf_meas.norm.pow_const (p - 2))).mul
        (Complex.continuous_conj.measurable.comp hTf_meas)).indicator (hE_meas n)
    have hg_norm : ∀ x, ‖g x‖ = (E n).indicator (fun y ↦ ‖Tf y‖ ^ (p - 1)) x := fun x ↦ by
      by_cases hx : x ∈ E n
      · simp only [g, Set.indicator_of_mem hx, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), RCLike.norm_conj]
        have hpos : 0 < ‖Tf x‖ := hx.2.1
        rw [← Real.rpow_add_one hpos.ne', show p - 2 + 1 = p - 1 by ring]
      · simp [g, hx]
    have hg_enorm_q : ∀ x, ‖g x‖ₑ ^ q = (E n).indicator (fun y ↦ ‖Tf y‖ₑ ^ p) x := fun x ↦ by
      by_cases hx : x ∈ E n
      · simp only [← ofReal_norm, hg_norm x, Set.indicator_of_mem hx]
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hq0.le,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
          ← Real.rpow_mul (norm_nonneg _),
          show (p - 1) * q = p by dsimp [q]; field_simp [(sub_pos.mpr hp1).ne']]
      · simp only [← ofReal_norm, hg_norm x, Set.indicator_of_notMem hx,
          ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hq0]
    have hIn_lt : ∫⁻ x in E n, ‖Tf x‖ₑ ^ p < ⊤ := by
      have hle : ∫⁻ x in E n, ‖Tf x‖ₑ ^ p ≤ ENNReal.ofReal ((n : ℝ) ^ p) * volume (E n) := by
        calc ∫⁻ x in E n, ‖Tf x‖ₑ ^ p
            ≤ ∫⁻ _ in E n, ENNReal.ofReal ((n : ℝ) ^ p) :=
              setLIntegral_mono' (hE_meas n) fun x hx ↦ by
                rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
                exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hx.2.2 hp0.le)
          _ = ENNReal.ofReal ((n : ℝ) ^ p) * volume (E n) := setLIntegral_const (E n) _
      exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hE_vol n))
    have hg_lq_eq : ∫⁻ x, ‖g x‖ₑ ^ q = ∫⁻ x in E n, ‖Tf x‖ₑ ^ p := by
      simp_rw [hg_enorm_q]
      exact lintegral_indicator (hE_meas n) _
    have hg_memq : MemLp g (ENNReal.ofReal q) volume := by
      rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
        ENNReal.ofReal_ne_top hg_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le, hg_lq_eq]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hIn_lt.ne
    -- Pointwise identity `Tf x * g x = (E n).indicator (‖Tf x‖^p)` as a nonnegative real in `ℂ`.
    have hpair_pt : ∀ x, Tf x * g x =
        (((E n).indicator (fun y ↦ ‖Tf y‖ ^ p) x : ℝ) : ℂ) := fun x ↦ by
      by_cases hx : x ∈ E n
      · simp only [g, Set.indicator_of_mem hx]
        have hmul : Tf x * (((‖Tf x‖ ^ (p - 2) : ℝ) : ℂ) * starRingEnd ℂ (Tf x)) =
            ((‖Tf x‖ ^ (p - 2) : ℝ) : ℂ) * (Tf x * starRingEnd ℂ (Tf x)) := by ring
        rw [hmul, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
        congr 1
        have hpos : 0 < ‖Tf x‖ := hx.2.1
        rw [← Real.rpow_natCast ‖Tf x‖ 2, ← Real.rpow_add hpos]
        congr 1; ring
      · simp [g, hx]
    have hIn_real_eq : ∫⁻ x in E n, ‖Tf x‖ₑ ^ p =
        ENNReal.ofReal (∫ x, (E n).indicator (fun y ↦ ‖Tf y‖ ^ p) x) := by
      have hint : Integrable ((E n).indicator (fun y ↦ ‖Tf y‖ ^ p)) volume := by
        refine ⟨(hTf_meas.norm.pow_const p).indicator (hE_meas n) |>.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_eNorm]
        have hrew : ∀ x, ‖(E n).indicator (fun y ↦ ‖Tf y‖ ^ p) x‖ₑ =
            (E n).indicator (fun y ↦ ‖Tf y‖ₑ ^ p) x := fun x ↦ by
          by_cases hx : x ∈ E n
          · simp only [Set.indicator_of_mem hx, ← ofReal_norm,
              Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
              ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
          · simp [hx]
        simp_rw [hrew]
        rwa [lintegral_indicator (hE_meas n)]
      have hnn : 0 ≤ᵐ[volume] (E n).indicator (fun y ↦ ‖Tf y‖ ^ p) :=
        ae_of_all _ fun x ↦ by
          by_cases hx : x ∈ E n
          · simp [hx, Real.rpow_nonneg (norm_nonneg _) _]
          · simp [hx]
      rw [ofReal_integral_eq_lintegral_ofReal hint hnn, ← lintegral_indicator (hE_meas n)]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ E n
      · simp only [Set.indicator_of_mem hx, ← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
      · simp [hx]
    have hdual : ∫⁻ x in E n, ‖Tf x‖ₑ ^ p ≤
        (∫⁻ x, ‖f x‖ₑ ^ p) ^ (1 / p) * (∫⁻ x, ‖signedGaussDyadicOp d K ε g x‖ₑ ^ q) ^ (1 / q) := by
      have hInt_eq : ∫ x, Tf x * g x =
          ((∫ x, (E n).indicator (fun y ↦ ‖Tf y‖ ^ p) x : ℝ) : ℂ) := by
        simp_rw [hpair_pt]
        exact integral_ofReal
      have hsymm := integral_signedGaussDyadicOp_mul ε hp1_e ENNReal.ofReal_ne_top hq1_e
        ENNReal.ofReal_ne_top hconj_e hf hg_meas hfLp hg_memq
      rw [hIn_real_eq]
      have hnn_int : 0 ≤ ∫ x, (E n).indicator (fun y ↦ ‖Tf y‖ ^ p) x :=
        integral_nonneg fun x ↦ by
          by_cases hx : x ∈ E n
          · simp [hx, Real.rpow_nonneg (norm_nonneg _) _]
          · simp [hx]
      calc ENNReal.ofReal (∫ x, (E n).indicator (fun y ↦ ‖Tf y‖ ^ p) x)
          = ‖((∫ x, (E n).indicator (fun y ↦ ‖Tf y‖ ^ p) x : ℝ) : ℂ)‖ₑ := by
            rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hnn_int]
        _ = ‖∫ x, Tf x * g x‖ₑ := by rw [hInt_eq]
        _ = ‖∫ x, f x * signedGaussDyadicOp d K ε g x‖ₑ := by rw [hsymm]
        _ ≤ ∫⁻ x, ‖f x * signedGaussDyadicOp d K ε g x‖ₑ := eNorm_integral_le_lintegral_eNorm _
        _ = ∫⁻ x, ‖f x‖ₑ * ‖signedGaussDyadicOp d K ε g x‖ₑ := by
            refine lintegral_congr fun x ↦ eNorm_mul _ _
        _ ≤ (∫⁻ x, ‖f x‖ₑ ^ p) ^ (1 / p) *
              (∫⁻ x, ‖signedGaussDyadicOp d K ε g x‖ₑ ^ q) ^ (1 / q) :=
            ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj hf.eNorm.aemeasurable
              (measurable_signedGaussDyadicOp d K ε hg_meas).eNorm.aemeasurable
    -- Substitute the `L^q` bound for `T_ε g` and cancel `(I_n)^{1/q}` since `I_n < ⊤`.
    let In : ℝ≥0∞ := ∫⁻ x in E n, ‖Tf x‖ₑ ^ p
    have hstep : In ≤ (ENNReal.ofReal Cq ^ (1 / q) * (∫⁻ x, ‖f x‖ₑ ^ p) ^ (1 / p)) *
        In ^ (1 / q) := by
      have hq_bd := hCq K ε hε hg_meas hg_memq
      rw [hg_lq_eq] at hq_bd
      calc In ≤ (∫⁻ x, ‖f x‖ₑ ^ p) ^ (1 / p) *
              (∫⁻ x, ‖signedGaussDyadicOp d K ε g x‖ₑ ^ q) ^ (1 / q) := hdual
        _ ≤ (∫⁻ x, ‖f x‖ₑ ^ p) ^ (1 / p) * (ENNReal.ofReal Cq * In) ^ (1 / q) :=
            mul_le_mul_right (ENNReal.rpow_le_rpow hq_bd (by positivity)) _
        _ = (ENNReal.ofReal Cq ^ (1 / q) * (∫⁻ x, ‖f x‖ₑ ^ p) ^ (1 / p)) * In ^ (1 / q) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]; ring
    by_cases hIn0 : In = 0
    · simp [In, hIn0]
    · have hpow_eq : In = In ^ (1 / p) * In ^ (1 / q) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
          one_div, one_div, hconj.inv_add_inv_eq_one, ENNReal.rpow_one]
      have hInq_ne0 : In ^ (1 / q) ≠ 0 := by
        intro h0
        have hqinv : 0 < 1 / q := one_div_pos.mpr hq0
        rcases ENNReal.rpow_eq_zero_iff.mp h0 with ⟨h, _⟩ | ⟨_, h⟩
        · exact hIn0 h
        · linarith
      have hInq_netop : In ^ (1 / q) ≠ ⊤ :=
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hIn_lt.ne).ne
      have hdiv : In ^ (1 / p) ≤ ENNReal.ofReal Cq ^ (1 / q) * (∫⁻ x, ‖f x‖ₑ ^ p) ^ (1 / p) := by
        have hmul : In ^ (1 / q) * In ^ (1 / p) ≤
            In ^ (1 / q) * (ENNReal.ofReal Cq ^ (1 / q) * (∫⁻ x, ‖f x‖ₑ ^ p) ^ (1 / p)) := by
          calc In ^ (1 / q) * In ^ (1 / p) = In := by rw [mul_comm, ← hpow_eq]
            _ ≤ (ENNReal.ofReal Cq ^ (1 / q) * (∫⁻ x, ‖f x‖ₑ ^ p) ^ (1 / p)) * In ^ (1 / q) :=
                hstep
            _ = In ^ (1 / q) * (ENNReal.ofReal Cq ^ (1 / q) * (∫⁻ x, ‖f x‖ₑ ^ p) ^ (1 / p)) :=
                mul_comm _ _
        exact ennreal_le_of_mul_le_mul_left_sq hInq_ne0 hInq_netop hmul
      calc In = (In ^ (1 / p)) ^ p := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
        _ ≤ (ENNReal.ofReal Cq ^ (1 / q) * (∫⁻ x, ‖f x‖ₑ ^ p) ^ (1 / p)) ^ p :=
            ENNReal.rpow_le_rpow hdiv hp0.le
        _ = ENNReal.ofReal Cp * ∫⁻ x, ‖f x‖ₑ ^ p := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
              one_div_mul_cancel hp0.ne', ENNReal.rpow_one, one_div_mul_eq_div,
              ENNReal.ofReal_rpow_of_pos hCq_pos]
  -- Monotone convergence `n → ∞`.
  have hsup_eq : ∀ x : Fin d → ℝ,
      ‖Tf x‖ₑ ^ p = ⨆ n : ℕ, (E n).indicator (fun y ↦ ‖Tf y‖ₑ ^ p) x := fun x ↦ by
    apply le_antisymm
    · by_cases h0 : Tf x = 0
      · simp [h0, ENNReal.zero_rpow_of_pos hp0]
      · have hpos : 0 < ‖Tf x‖ := norm_pos_iff.mpr h0
        have hex : ∃ n : ℕ, x ∈ E n := by
          obtain ⟨N1, hN1⟩ := exists_nat_ge ‖Tf x‖
          have hfin : ∃ N2 : ℕ, ∀ j : Fin d, |x j| ≤ (N2 : ℝ) := by
            obtain ⟨N2, hN2⟩ := exists_nat_ge (∑ j : Fin d, |x j|)
            refine ⟨N2, fun j ↦ (Finset.single_le_sum (fun i _ ↦ abs_nonneg (x i))
              (Finset.mem_univ j)).trans hN2⟩
          obtain ⟨N2, hN2⟩ := hfin
          refine ⟨max N1 N2, fun j _ ↦ ?_, hpos, hN1.trans (by exact_mod_cast le_max_left N1 N2)⟩
          have habs : |x j| ≤ (max N1 N2 : ℕ) :=
            (hN2 j).trans (by exact_mod_cast le_max_right N1 N2)
          exact abs_le.mp habs
        obtain ⟨n, hxn⟩ := hex
        exact le_iSup_of_le n (by simp [Set.indicator_of_mem hxn])
    · refine iSup_le fun n ↦ ?_
      by_cases hx : x ∈ E n
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx]
  calc ∫⁻ x, ‖Tf x‖ₑ ^ p
      = ∫⁻ x, ⨆ n : ℕ, (E n).indicator (fun y ↦ ‖Tf y‖ₑ ^ p) x :=
        lintegral_congr hsup_eq
    _ = ⨆ n : ℕ, ∫⁻ x, (E n).indicator (fun y ↦ ‖Tf y‖ₑ ^ p) x :=
        lintegral_iSup (fun n ↦ (hTf_meas.eNorm.pow_const p).indicator (hE_meas n))
          (fun m n hmn x ↦ by
            by_cases hm : x ∈ E m
            · simp [Set.indicator_of_mem hm, Set.indicator_of_mem (hE_mono hmn hm)]
            · simp [Set.indicator_of_notMem hm])
    _ = ⨆ n : ℕ, ∫⁻ x in E n, ‖Tf x‖ₑ ^ p :=
        iSup_congr fun n ↦ lintegral_indicator (hE_meas n) _
    _ ≤ ENNReal.ofReal Cp * ∫⁻ x, ‖f x‖ₑ ^ p := iSup_le hbound_n

end Duality

/-! ### 3. Rademacher–Jensen Lower Bound and Full $1 < p < \infty$ Square Function Theorem -/

section FullSquareFunction

private def rademacherSign {K : ℕ} (σ : Fin (K + 1) → Bool) (k : Fin (K + 1)) : ℝ :=
  if σ k then 1 else -1

private lemma abs_rademacherSign {K : ℕ} (σ : Fin (K + 1) → Bool) (k : Fin (K + 1)) :
    |rademacherSign σ k| ≤ 1 := by
  dsimp [rademacherSign]; split_ifs <;> norm_num

private lemma rademacherSign_sq {K : ℕ} (σ : Fin (K + 1) → Bool) (k : Fin (K + 1)) :
    rademacherSign σ k * rademacherSign σ k = 1 := by
  dsimp [rademacherSign]; split_ifs <;> norm_num

/-- Rademacher orthogonality on $\{-1, +1\}^{K+1}$:
$\sum_{\sigma} |\sum_k \sigma_k a_k|^2 = 2^{K+1} \sum_k |a_k|^2$. -/
private lemma sum_rademacher_norm_sq {K : ℕ} (a : Fin (K + 1) → ℂ) :
    ∑ σ : Fin (K + 1) → Bool, ‖∑ k : Fin (K + 1), (rademacherSign σ k : ℂ) * a k‖ ^ 2 =
      (2 : ℝ) ^ (K + 1) * ∑ k : Fin (K + 1), ‖a k‖ ^ 2 := by
  have hexpand : ∀ σ : Fin (K + 1) → Bool,
      ‖∑ k : Fin (K + 1), (rademacherSign σ k : ℂ) * a k‖ ^ 2 =
        ∑ j : Fin (K + 1), ∑ k : Fin (K + 1),
          (rademacherSign σ j * rademacherSign σ k) * (a j * starRingEnd ℂ (a k)).re := by
    intro σ
    have h1 : (‖∑ k : Fin (K + 1), (rademacherSign σ k : ℂ) * a k‖ ^ 2 : ℝ) =
        ((∑ j : Fin (K + 1), (rademacherSign σ j : ℂ) * a j) *
          starRingEnd ℂ (∑ k : Fin (K + 1), (rademacherSign σ k : ℂ) * a k)).re := by
      rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [h1, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, map_mul, Complex.conj_ofReal, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hmul : ((rademacherSign σ j : ℂ) * a j) *
        ((rademacherSign σ k : ℂ) * starRingEnd ℂ (a k)) =
        (((rademacherSign σ j * rademacherSign σ k : ℝ) : ℂ) *
          (a j * starRingEnd ℂ (a k))) := by push_cast; ring
    rw [hmul, Complex.re_ofReal_mul]
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  have hinner : ∀ j : Fin (K + 1),
      (∑ σ : Fin (K + 1) → Bool, ∑ k : Fin (K + 1),
        (rademacherSign σ j * rademacherSign σ k) * (a j * starRingEnd ℂ (a k)).re) =
      (2 : ℝ) ^ (K + 1) * ‖a j‖ ^ 2 := by
    intro j
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single j]
    · simp_rw [rademacherSign_sq, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      congr 1
      rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    · intro k _ hkj
      rw [← Finset.sum_mul]
      have horth : ∑ σ : Fin (K + 1) → Bool, rademacherSign σ j * rademacherSign σ k = 0 := by
        let flip : (Fin (K + 1) → Bool) ≃ (Fin (K + 1) → Bool) :=
          { toFun := fun σ ↦ Function.update σ j (!(σ j))
            invFun := fun σ ↦ Function.update σ j (!(σ j))
            left_inv := fun σ ↦ by ext i; by_cases hi : i = j <;> simp [hi]
            right_inv := fun σ ↦ by ext i; by_cases hi : i = j <;> simp [hi] }
        have hneg : ∑ σ : Fin (K + 1) → Bool, rademacherSign σ j * rademacherSign σ k =
            -(∑ σ : Fin (K + 1) → Bool, rademacherSign σ j * rademacherSign σ k) := by
          conv_lhs => rw [← Equiv.sum_comp flip]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          have h1 : rademacherSign (flip σ) j = -rademacherSign σ j := by
            simp only [flip, rademacherSign, Equiv.coe_fn_mk, Function.update_self]
            cases σ j <;> norm_num
          have h2 : rademacherSign (flip σ) k = rademacherSign σ k := by
            simp only [flip, rademacherSign, Equiv.coe_fn_mk, Function.update_of_ne hkj]
          rw [h1, h2]; ring
        linarith
      rw [horth, zero_mul]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp_rw [hinner, ← Finset.mul_sum]

/-- Elementary Rademacher–Jensen lower inequality for $p \ge 2$ (with sharp constant $1$):
$\left(\sum_{k=0}^K \|a_k\|^2\right)^{p/2} \le
  2^{-(K+1)} \sum_\sigma \left\|\sum_{k=0}^K \sigma_k a_k\right\|^p$. -/
private lemma rpow_half_sum_sq_le_avg_rademacher {K : ℕ} {p : ℝ} (hp2 : 2 ≤ p)
    (a : Fin (K + 1) → ℂ) :
    (∑ k : Fin (K + 1), ‖a k‖ ^ 2) ^ (p / 2) ≤
      ((2 : ℝ) ^ (K + 1))⁻¹ *
        ∑ σ : Fin (K + 1) → Bool, ‖∑ k : Fin (K + 1), (rademacherSign σ k : ℂ) * a k‖ ^ p := by
  let w : (Fin (K + 1) → Bool) → ℝ := fun _ ↦ ((2 : ℝ) ^ (K + 1))⁻¹
  let u : (Fin (K + 1) → Bool) → ℝ :=
    fun σ ↦ ‖∑ k : Fin (K + 1), (rademacherSign σ k : ℂ) * a k‖ ^ 2
  have hw_nn : ∀ σ ∈ (Finset.univ : Finset (Fin (K + 1) → Bool)), 0 ≤ w σ :=
    fun _ _ ↦ by dsimp [w]; positivity
  have hw_sum : ∑ σ : Fin (K + 1) → Bool, w σ = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ (by positivity)
  have hu_mem : ∀ σ ∈ (Finset.univ : Finset (Fin (K + 1) → Bool)), u σ ∈ Set.Ici (0 : ℝ) :=
    fun _ _ ↦ sq_nonneg _
  have hconv : ConvexOn ℝ (Set.Ici 0) (fun t : ℝ ↦ t ^ (p / 2)) :=
    convexOn_rpow (by linarith)
  have hjensen := hconv.map_sum_le hw_nn hw_sum hu_mem
  have havg_eq : ∑ σ : Fin (K + 1) → Bool, w σ • u σ = ∑ k : Fin (K + 1), ‖a k‖ ^ 2 := by
    simp only [w, u, smul_eq_mul, ← Finset.mul_sum, sum_rademacher_norm_sq, ← mul_assoc,
      inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ (K + 1) ≠ 0), one_mul]
  rw [havg_eq] at hjensen
  refine hjensen.trans_eq ?_
  simp only [w, u, smul_eq_mul, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
  congr 1; push_cast; ring

/-- **Full $L^p$ anisotropic Gaussian–dyadic square function inequality** for every
$1 < p < \infty$ and every dimension $d \ge 0$. -/
public theorem exists_lintegral_anisoGaussDyadicSq_rpow_le (d : ℕ) {p : ℝ} (hp1 : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : (Fin d → ℝ) → ℂ}, Measurable f →
      MemLp f (ENNReal.ofReal p) volume →
        ∫⁻ x : Fin d → ℝ, anisoGaussDyadicSq d f x ^ p ≤
          ENNReal.ofReal C * ∫⁻ x : Fin d → ℝ, ‖f x‖ₑ ^ p := by
  rcases le_or_gt p 2 with hp2 | hp2
  · exact exists_lintegral_anisoGaussDyadicSq_rpow_le_of_le_two d hp1 hp2
  obtain ⟨Cp, hCp_pos, hCp⟩ := exists_lintegral_signedGaussDyadicOp_rpow_le_of_gt_two d hp2
  have hp0 : 0 < p := by linarith
  refine ⟨Cp, hCp_pos, fun {f} hf hfLp ↦ ?_⟩
  let S_K : ℕ → (Fin d → ℝ) → ℝ≥0∞ := fun K x ↦
    (∑ k : Fin (K + 1), ‖anisoGaussAvg d k.1 f x - anisoDyadicAvg d k.1 f x‖ₑ ^ (2 : ℝ)) ^ (p / 2)
  have hSK_meas : ∀ K, Measurable (S_K K) := fun K ↦
    (Finset.measurable_sum _ fun k _ ↦
      ((measurable_anisoGaussAvg d k.1 hf).sub
        (measurable_anisoDyadicAvg d k.1 f)).eNorm.pow_const (2 : ℝ)).pow_const (p / 2)
  have hSK_mono : Monotone S_K := fun K₁ K₂ hK x ↦ by
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    let g : ℕ → ℝ≥0∞ := fun k ↦ ‖anisoGaussAvg d k f x - anisoDyadicAvg d k f x‖ₑ ^ (2 : ℝ)
    rw [Fin.sum_univ_eq_sum_range g (K₁ + 1), Fin.sum_univ_eq_sum_range g (K₂ + 1)]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have hSK_bound : ∀ K : ℕ, ∫⁻ x, S_K K x ≤ ENNReal.ofReal Cp * ∫⁻ x, ‖f x‖ₑ ^ p := by
    intro K
    have hpt : ∀ x : Fin d → ℝ, S_K K x ≤
        ENNReal.ofReal (((2 : ℝ) ^ (K + 1))⁻¹) *
          ∑ σ : Fin (K + 1) → Bool, ‖signedGaussDyadicOp d K (rademacherSign σ) f x‖ₑ ^ p := by
      intro x
      let a : Fin (K + 1) → ℂ := fun k ↦ anisoGaussAvg d k.1 f x - anisoDyadicAvg d k.1 f x
      have hlhs : S_K K x = ENNReal.ofReal ((∑ k : Fin (K + 1), ‖a k‖ ^ 2) ^ (p / 2)) := by
        dsimp only [S_K, a]
        rw [← ENNReal.ofReal_rpow_of_nonneg
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity),
          ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _), ENNReal.rpow_two]
      have hrhs : ENNReal.ofReal (((2 : ℝ) ^ (K + 1))⁻¹) *
            ∑ σ : Fin (K + 1) → Bool, ‖signedGaussDyadicOp d K (rademacherSign σ) f x‖ₑ ^ p =
          ENNReal.ofReal (((2 : ℝ) ^ (K + 1))⁻¹ *
            ∑ σ : Fin (K + 1) → Bool,
              ‖∑ k : Fin (K + 1), (rademacherSign σ k : ℂ) * a k‖ ^ p) := by
        rw [ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _]
        congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [signedGaussDyadicOp_def, ← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
      rw [hlhs, hrhs]
      exact ENNReal.ofReal_le_ofReal (rpow_half_sum_sq_le_avg_rademacher hp2.le a)
    calc ∫⁻ x, S_K K x
        ≤ ∫⁻ x, ENNReal.ofReal (((2 : ℝ) ^ (K + 1))⁻¹) *
            ∑ σ : Fin (K + 1) → Bool, ‖signedGaussDyadicOp d K (rademacherSign σ) f x‖ₑ ^ p :=
          lintegral_mono hpt
      _ = ENNReal.ofReal (((2 : ℝ) ^ (K + 1))⁻¹) *
            ∑ σ : Fin (K + 1) → Bool,
              ∫⁻ x, ‖signedGaussDyadicOp d K (rademacherSign σ) f x‖ₑ ^ p := by
          rw [lintegral_const_mul _ (Finset.measurable_sum _ fun σ _ ↦
            (measurable_signedGaussDyadicOp d K (rademacherSign σ) hf).eNorm.pow_const p),
            lintegral_finsetSum' _ fun σ _ ↦
              ((measurable_signedGaussDyadicOp d K (rademacherSign σ) hf).eNorm.pow_const
                p).aemeasurable]
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ (K + 1))⁻¹) *
            ∑ _σ : Fin (K + 1) → Bool, ENNReal.ofReal Cp * ∫⁻ x, ‖f x‖ₑ ^ p :=
          mul_le_mul_right (Finset.sum_le_sum fun σ _ ↦
            hCp K (rademacherSign σ) (abs_rademacherSign σ) hf hfLp) _
      _ = ENNReal.ofReal Cp * ∫⁻ x, ‖f x‖ₑ ^ p := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            show ((2 ^ (K + 1) : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ (K + 1)) by
              rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, Nat.cast_pow,
                Nat.cast_ofNat],
            ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
            ENNReal.ofReal_one, one_mul]
  have hsup_eq : ∀ x : Fin d → ℝ, anisoGaussDyadicSq d f x ^ p = ⨆ K : ℕ, S_K K x := by
    intro x
    let g : ℕ → ℝ≥0∞ := fun k ↦ ‖anisoGaussAvg d k f x - anisoDyadicAvg d k f x‖ₑ ^ (2 : ℝ)
    rw [anisoGaussDyadicSq_def, ← ENNReal.rpow_mul, one_div_mul_eq_div,
      ENNReal.tsum_eq_iSup_nat]
    have hiSup : (⨆ N : ℕ, ∑ k ∈ Finset.range N, g k) ^ (p / 2) =
        ⨆ N : ℕ, (∑ k ∈ Finset.range N, g k) ^ (p / 2) :=
      ENNReal.iSup_rpow_of_nonneg (by positivity) (fun N ↦ ∑ k ∈ Finset.range N, g k)
    rw [hiSup]
    apply le_antisymm
    · refine iSup_le fun N ↦ ?_
      cases N with
      | zero => simp [ENNReal.zero_rpow_of_pos (by positivity : 0 < p / 2)]
      | succ K =>
        refine le_iSup_of_le K ?_
        dsimp only [S_K, g]
        rw [Fin.sum_univ_eq_sum_range g (K + 1)]
    · refine iSup_le fun K ↦ le_iSup_of_le (K + 1) ?_
      dsimp only [S_K, g]
      rw [Fin.sum_univ_eq_sum_range g (K + 1)]
  calc ∫⁻ x, anisoGaussDyadicSq d f x ^ p
      = ∫⁻ x, ⨆ K : ℕ, S_K K x := lintegral_congr hsup_eq
    _ = ⨆ K : ℕ, ∫⁻ x, S_K K x := lintegral_iSup hSK_meas hSK_mono
    _ ≤ ENNReal.ofReal Cp * ∫⁻ x, ‖f x‖ₑ ^ p := iSup_le hSK_bound

/-- **`eLpNorm` form of the full $L^p$ ($1 < p < \infty$) Gaussian–dyadic square function
inequality**, ready for direct combination with `MartingaleVariation`. -/
public theorem exists_eLpNorm_anisoGaussDyadicSq_le (d : ℕ) {p : ℝ≥0∞} (hp1 : 1 < p)
    (hpt : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ {f : (Fin d → ℝ) → ℂ}, Measurable f → MemLp f p volume →
      eLpNorm (anisoGaussDyadicSq d f) p volume ≤ (C : ℝ≥0∞) * eLpNorm f p volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  set pr : ℝ := p.toReal
  have hpr1 : 1 < pr := by
    simpa [pr] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt).mpr hp1
  have hpr0 : 0 < pr := by linarith
  have hp_eq : p = ENNReal.ofReal pr := (ENNReal.ofReal_toReal hpt).symm
  obtain ⟨C, hC_pos, hC⟩ := exists_lintegral_anisoGaussDyadicSq_rpow_le d hpr1
  let Cnn : ℝ≥0 := ⟨C ^ (1 / pr), Real.rpow_nonneg hC_pos.le _⟩
  refine ⟨Cnn, fun {f} hf hfLp ↦ ?_⟩
  have hfLp' : MemLp f (ENNReal.ofReal pr) volume := hp_eq ▸ hfLp
  have hbase := hC hf hfLp'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
      (measurable_anisoGaussDyadicSq d hf).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hf.aestronglyMeasurable]
  change (∫⁻ x, ‖anisoGaussDyadicSq d f x‖ₑ ^ pr) ^ (1 / pr) ≤
    (Cnn : ℝ≥0∞) * (∫⁻ x, ‖f x‖ₑ ^ pr) ^ (1 / pr)
  have hCnn_eq : (Cnn : ℝ≥0∞) = ENNReal.ofReal C ^ (1 / pr) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_rpow_of_pos hC_pos).symm
  rw [hCnn_eq, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  exact ENNReal.rpow_le_rpow (by simpa only [eNorm_eq_self] using hbase) (by positivity)

end FullSquareFunction

end MeasureTheory.ContinuousPolyVar
