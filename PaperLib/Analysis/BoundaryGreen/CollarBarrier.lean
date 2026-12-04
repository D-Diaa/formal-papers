module

public import PaperLib.Analysis.BoundaryGreen.DistanceCollar

import PaperLib.Analysis.EllipticPDE.DomainGeometry
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Collar Barrier Calculus and Boundary-Strip Integrability

This module develops two foundational analytic estimates on bounded `C²` domains
`Ω ⊆ ℝ^N` (`EuclideanSpace ℝ (Fin N)`, `1 ≤ N`):

1. **Elliptic collar barrier calculus**: power barriers `ρ_tilde(x) ^ τ` (`0 < τ < 2`, `τ ≠ 1`,
   superharmonic for `0 < τ < 1` and subharmonic for `1 < τ < 2`) and logarithmic barriers
   `ρ_tilde(x) * log (1 / ρ_tilde(x))` built from a `C²` collar defining function `ρ_tilde`, with
   two-sided `-Δ` bounds comparable to `(Metric.boundaryDist Ω x) ^ (τ - 2)` and
   `(Metric.boundaryDist Ω x)⁻¹` on a boundary strip.
2. **Linear boundary-strip volume bound and distance integrability**: `O(δ)` Lebesgue volume
   bound `volume.real (Metric.boundaryStrip Ω δ) ≤ C_strip * δ`, sharp integrability of
   `(Metric.boundaryDist Ω x) ^ α` for `α > -1` (with `1D` sharpness witness for `α ≤ -1`), and
   integrability of `|Real.log (Metric.boundaryDist Ω x)|` on `Ω`.

## Main declarations

* `TauCeti.PDE.IsC2Domain.exists_collar_rpow_barrier`: two-sided `-Δ (ρ_tilde ^ τ)` barrier bounds
  on a boundary strip for `0 < τ < 2`, `τ ≠ 1`.
* `TauCeti.PDE.IsC2Domain.exists_collar_log_barrier`: two-sided `-Δ (ρ_tilde * log (1 / ρ_tilde))`
  supersolution barrier bounds on a boundary strip.
* `TauCeti.PDE.IsC2Domain.exists_volume_real_boundaryStrip_le`: linear boundary-strip volume bound
  `volume.real (Metric.boundaryStrip Ω δ) ≤ C_strip * δ` for all `δ > 0`.
* `TauCeti.PDE.IsC2Domain.integrableOn_boundaryDist_rpow`: `IntegrableOn` of
  `(Metric.boundaryDist Ω x) ^ α` on `Ω` for `α > -1`.
* `TauCeti.PDE.not_integrableOn_Ioo_zero_one_boundaryDist_rpow`: `1D` non-integrability witness for
  `α ≤ -1`.
* `TauCeti.PDE.IsC2Domain.integrableOn_abs_log_boundaryDist`: `IntegrableOn` of
  `|Real.log (Metric.boundaryDist Ω x)|` on `Ω`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open PaperLib.PDE
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

/-! ### 1. Collar barrier calculus on bounded `C²` domains -/

section CollarBarriers

private lemma contDiffAt_rpow_pos (τ : ℝ) {t : ℝ} (ht : 0 < t) :
    ContDiffAt ℝ 2 (fun s : ℝ ↦ s ^ τ) t :=
  contDiffAt_id.rpow_const_of_ne ht.ne'

private lemma deriv_rpow_pos (τ : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (fun s : ℝ ↦ s ^ τ) t = τ * t ^ (τ - 1) :=
  (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).deriv

private lemma deriv_deriv_rpow_pos (τ : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (deriv (fun s : ℝ ↦ s ^ τ)) t = τ * (τ - 1) * t ^ (τ - 2) := by
  have hev : deriv (fun s : ℝ ↦ s ^ τ) =ᶠ[𝓝 t] fun s : ℝ ↦ τ * s ^ (τ - 1) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact deriv_rpow_pos τ hs
  rw [hev.deriv_eq,
    (((Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul τ)).deriv]
  have hexp : τ - 1 - 1 = τ - 2 := by ring
  rw [hexp]; ring

private lemma neg_laplacian_rpow_comp {N : ℕ} {ρ_tilde : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hρ : ContDiffAt ℝ 2 ρ_tilde x)
    (hρ_pos : 0 < ρ_tilde x) (τ : ℝ) :
    ContDiffAt ℝ 2 (fun y ↦ ρ_tilde y ^ τ) x ∧
      -Δ (fun y ↦ ρ_tilde y ^ τ) x =
        τ * ρ_tilde x ^ (τ - 2) * ((1 - τ) * ‖∇ ρ_tilde x‖ ^ 2 - ρ_tilde x * Δ ρ_tilde x) := by
  let F : ℝ → ℝ := fun t ↦ t ^ τ
  have hF : ContDiffAt ℝ 2 F (ρ_tilde x) := contDiffAt_rpow_pos τ hρ_pos
  have hcomp : ContDiffAt ℝ 2 (F ∘ ρ_tilde) x := hF.comp x hρ
  have hlap := hF.laplacian_comp hρ
  rw [deriv_rpow_pos τ hρ_pos, deriv_deriv_rpow_pos τ hρ_pos] at hlap
  have hsplit : ρ_tilde x ^ (τ - 1) = ρ_tilde x ^ (τ - 2) * ρ_tilde x := by
    calc ρ_tilde x ^ (τ - 1) = ρ_tilde x ^ ((τ - 2) + 1) := by congr 1; ring
      _ = ρ_tilde x ^ (τ - 2) * ρ_tilde x ^ (1 : ℝ) := Real.rpow_add hρ_pos (τ - 2) 1
      _ = ρ_tilde x ^ (τ - 2) * ρ_tilde x := by rw [Real.rpow_one]
  refine ⟨hcomp, ?_⟩
  change -Δ (F ∘ ρ_tilde) x = _
  rw [hlap, hsplit]
  ring

private lemma contDiffAt_mul_log_inv_pos {t : ℝ} (ht : 0 < t) :
    ContDiffAt ℝ 2 (fun s : ℝ ↦ s * Real.log (1 / s)) t :=
  contDiffAt_id.mul ((Real.contDiffAt_log.mpr (div_ne_zero one_ne_zero ht.ne')).comp t
    (contDiffAt_const.div contDiffAt_id ht.ne'))

private lemma hasDerivAt_mul_log_inv_pos {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ s * Real.log (1 / s)) (Real.log (1 / t) - 1) t := by
  have hd_inv : HasDerivAt (fun s : ℝ ↦ 1 / s) (-(1 / t ^ 2)) t := by
    simpa [one_div] using hasDerivAt_inv ht.ne'
  have hd_log : HasDerivAt (fun s : ℝ ↦ Real.log (1 / s)) ((-(1 / t ^ 2)) / (1 / t)) t :=
    hd_inv.log (div_ne_zero one_ne_zero ht.ne')
  refine ((hasDerivAt_id t).mul hd_log).congr_deriv ?_
  have hsimp : 1 * Real.log (1 / t) + t * (-(1 / t ^ 2) / (1 / t)) = Real.log (1 / t) - 1 := by
    field_simp [ht.ne']
    ring
  exact hsimp

private lemma deriv_mul_log_inv_pos {t : ℝ} (ht : 0 < t) :
    deriv (fun s : ℝ ↦ s * Real.log (1 / s)) t = Real.log (1 / t) - 1 :=
  (hasDerivAt_mul_log_inv_pos ht).deriv

private lemma deriv_deriv_mul_log_inv_pos {t : ℝ} (ht : 0 < t) :
    deriv (deriv (fun s : ℝ ↦ s * Real.log (1 / s))) t = -t⁻¹ := by
  have hev : deriv (fun s : ℝ ↦ s * Real.log (1 / s)) =ᶠ[𝓝 t]
      fun s : ℝ ↦ Real.log (1 / s) - 1 := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact deriv_mul_log_inv_pos hs
  rw [hev.deriv_eq]
  have hd_inv : HasDerivAt (fun s : ℝ ↦ 1 / s) (-(1 / t ^ 2)) t := by
    simpa [one_div] using hasDerivAt_inv ht.ne'
  have hd : HasDerivAt (fun s : ℝ ↦ Real.log (1 / s) - 1) ((-(1 / t ^ 2)) / (1 / t)) t :=
    (hd_inv.log (div_ne_zero one_ne_zero ht.ne')).sub_const 1
  rw [hd.deriv]
  field_simp [ht.ne']

private lemma neg_laplacian_mul_log_inv_comp {N : ℕ} {ρ_tilde : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hρ : ContDiffAt ℝ 2 ρ_tilde x)
    (hρ_pos : 0 < ρ_tilde x) :
    ContDiffAt ℝ 2 (fun y ↦ ρ_tilde y * Real.log (1 / ρ_tilde y)) x ∧
      -Δ (fun y ↦ ρ_tilde y * Real.log (1 / ρ_tilde y)) x =
        (ρ_tilde x)⁻¹ *
          (‖∇ ρ_tilde x‖ ^ 2 - ρ_tilde x * (Real.log (1 / ρ_tilde x) - 1) * Δ ρ_tilde x) := by
  let G : ℝ → ℝ := fun t ↦ t * Real.log (1 / t)
  have hG : ContDiffAt ℝ 2 G (ρ_tilde x) := contDiffAt_mul_log_inv_pos hρ_pos
  have hcomp : ContDiffAt ℝ 2 (G ∘ ρ_tilde) x := hG.comp x hρ
  have hlap := hG.laplacian_comp hρ
  rw [deriv_mul_log_inv_pos hρ_pos, deriv_deriv_mul_log_inv_pos hρ_pos] at hlap
  refine ⟨hcomp, ?_⟩
  change -Δ (G ∘ ρ_tilde) x = _
  rw [hlap]
  have hmul : (ρ_tilde x)⁻¹ * ρ_tilde x = 1 := inv_mul_cancel₀ hρ_pos.ne'
  calc -(-(ρ_tilde x)⁻¹ * ‖∇ ρ_tilde x‖ ^ 2 + (Real.log (1 / ρ_tilde x) - 1) * Δ ρ_tilde x)
      = (ρ_tilde x)⁻¹ * ‖∇ ρ_tilde x‖ ^ 2 -
          ((ρ_tilde x)⁻¹ * ρ_tilde x) * (Real.log (1 / ρ_tilde x) - 1) * Δ ρ_tilde x := by
        rw [hmul]; ring
    _ = (ρ_tilde x)⁻¹ *
          (‖∇ ρ_tilde x‖ ^ 2 - ρ_tilde x * (Real.log (1 / ρ_tilde x) - 1) * Δ ρ_tilde x) := by
        ring

private lemma mul_abs_log_inv_sub_one_le_three_sqrt {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    t * |Real.log (1 / t) - 1| ≤ 3 * Real.sqrt t := by
  have h1t : 1 ≤ 1 / t := (one_le_div ht0).mpr ht1
  have hlog_nn : 0 ≤ Real.log (1 / t) := Real.log_nonneg h1t
  have hs_pos : 0 < Real.sqrt (1 / t) := Real.sqrt_pos.mpr (div_pos one_pos ht0)
  have hlog_sq : Real.log (1 / t) = 2 * Real.log (Real.sqrt (1 / t)) := by
    have hsq : Real.sqrt (1 / t) ^ 2 = 1 / t := Real.sq_sqrt (div_nonneg zero_le_one ht0.le)
    conv_lhs => rw [← hsq, Real.log_pow]
    norm_num
  have hlog_le : Real.log (1 / t) ≤ 2 * Real.sqrt (1 / t) := by
    linarith [Real.log_le_sub_one_of_pos hs_pos]
  have ht_mul_sqrt : t * Real.sqrt (1 / t) = Real.sqrt t := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, mul_one_div,
      div_eq_iff (Real.sqrt_pos.mpr ht0).ne', Real.mul_self_sqrt ht0.le]
  have ht_le_sqrt : t ≤ Real.sqrt t := by
    have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
    have hs_le1 : Real.sqrt t ≤ 1 := (Real.sqrt_le_sqrt ht1).trans_eq Real.sqrt_one
    nlinarith [Real.sqrt_nonneg t]
  have habs : |Real.log (1 / t) - 1| ≤ Real.log (1 / t) + 1 := by
    calc |Real.log (1 / t) - 1| ≤ |Real.log (1 / t)| + |(1 : ℝ)| := abs_sub _ _
      _ = Real.log (1 / t) + 1 := by rw [abs_of_nonneg hlog_nn, abs_one]
  calc t * |Real.log (1 / t) - 1|
      ≤ t * (Real.log (1 / t) + 1) := mul_le_mul_of_nonneg_left habs ht0.le
    _ ≤ t * (2 * Real.sqrt (1 / t) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) ht0.le
    _ = 2 * (t * Real.sqrt (1 / t)) + t := by ring
    _ = 2 * Real.sqrt t + t := by rw [ht_mul_sqrt]
    _ ≤ 3 * Real.sqrt t := by linarith

/-- **Collar power barrier calculus** on a bounded `C²` domain `Ω ⊆ ℝ^N` (`1 ≤ N`): for
`0 < τ < 2` with `τ ≠ 1`, using a `C²` collar defining function `ρ_tilde` on a boundary strip,
`ρ_tilde ^ τ` is `C²` on a narrower boundary strip `Metric.boundaryStrip Ω δ_τ` and satisfies
two-sided `-Δ` bounds comparable to `(Metric.boundaryDist Ω x) ^ (τ - 2)`, positive when `τ < 1`
and negative when `1 < τ`. -/
theorem IsC2Domain.exists_collar_rpow_barrier {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ2 : τ < 2) (hτ1 : τ ≠ 1) :
    ∃ (δ₀ : ℝ) (W : Set (EuclideanSpace ℝ (Fin N)))
      (ρ_tilde : EuclideanSpace ℝ (Fin N) → ℝ)
      (c₁ c₂ c₃ c₄ M₀ δ_τ α₁ α₂ : ℝ),
      0 < δ₀ ∧ IsOpen W ∧ frontier Ω ⊆ W ∧
      closure (Metric.boundaryStrip Ω δ₀) ⊆ W ∧
      ContDiffOn ℝ 2 ρ_tilde W ∧
      (∀ x ∈ frontier Ω, ρ_tilde x = 0) ∧
      0 < c₁ ∧ c₁ ≤ c₂ ∧ 0 < c₃ ∧ c₃ ≤ c₄ ∧ 0 ≤ M₀ ∧
      (∀ x ∈ Metric.boundaryStrip Ω δ₀,
        c₁ * Metric.boundaryDist Ω x ≤ ρ_tilde x ∧
        ρ_tilde x ≤ c₂ * Metric.boundaryDist Ω x ∧
        c₃ ≤ ‖∇ ρ_tilde x‖ ∧
        ‖∇ ρ_tilde x‖ ≤ c₄ ∧
        |Δ ρ_tilde x| ≤ M₀) ∧
      δ_τ ∈ Set.Ioc 0 δ₀ ∧
      0 < α₁ ∧ α₁ ≤ α₂ ∧
      ∀ x ∈ Metric.boundaryStrip Ω δ_τ,
        ContDiffAt ℝ 2 (fun y ↦ ρ_tilde y ^ τ) x ∧
        (τ < 1 →
          α₁ * (Metric.boundaryDist Ω x) ^ (τ - 2) ≤ -Δ (fun y ↦ ρ_tilde y ^ τ) x ∧
          -Δ (fun y ↦ ρ_tilde y ^ τ) x ≤ α₂ * (Metric.boundaryDist Ω x) ^ (τ - 2)) ∧
        (1 < τ →
          -α₂ * (Metric.boundaryDist Ω x) ^ (τ - 2) ≤ -Δ (fun y ↦ ρ_tilde y ^ τ) x ∧
          -Δ (fun y ↦ ρ_tilde y ^ τ) x ≤ -α₁ * (Metric.boundaryDist Ω x) ^ (τ - 2)) := by
  obtain ⟨δ₀, W, ρ_tilde, c₁, c₂, c₃, c₄, M₀, hδ₀, hW, hfrW, hclW, hρ_cd, hρ_fr,
    hc₁, hc₁₂, hc₃, hc₃₄, hM₀, hstrip⟩ := hΩ.exists_collarDefiningFunction
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  have hc₄ : 0 < c₄ := hc₃.trans_le hc₃₄
  have habs_τ1 : 0 < |τ - 1| := abs_pos.mpr (sub_ne_zero.mpr hτ1)
  let δ_τ : ℝ := min δ₀ (|τ - 1| * c₃ ^ 2 / (2 * (c₂ * M₀ + 1)))
  have hδ_τ_pos : 0 < δ_τ := lt_min hδ₀ (by positivity)
  have hδ_τ_le : δ_τ ≤ δ₀ := min_le_left _ _
  let α₁ : ℝ := (1 / 2) * τ * |τ - 1| * c₃ ^ 2 * c₂ ^ (τ - 2)
  let α₂ : ℝ := (3 / 2) * τ * |τ - 1| * c₄ ^ 2 * c₁ ^ (τ - 2)
  have hα₁_pos : 0 < α₁ := by
    have hpow : 0 < c₂ ^ (τ - 2) := Real.rpow_pos_of_pos hc₂ _
    positivity
  have hα₁₂ : α₁ ≤ α₂ := by
    have hc34_sq : c₃ ^ 2 ≤ c₄ ^ 2 := sq_le_sq' (by linarith) hc₃₄
    have hc21_pow : c₂ ^ (τ - 2) ≤ c₁ ^ (τ - 2) :=
      Real.rpow_le_rpow_of_nonpos hc₁ hc₁₂ (by linarith)
    dsimp only [α₁, α₂]
    gcongr
    linarith
  refine ⟨δ₀, W, ρ_tilde, c₁, c₂, c₃, c₄, M₀, δ_τ, α₁, α₂,
    hδ₀, hW, hfrW, hclW, hρ_cd, hρ_fr, hc₁, hc₁₂, hc₃, hc₃₄, hM₀, hstrip,
    ⟨hδ_τ_pos, hδ_τ_le⟩, hα₁_pos, hα₁₂, fun x hx ↦ ?_⟩
  have hx₀ : x ∈ Metric.boundaryStrip Ω δ₀ := Metric.boundaryStrip_mono_right Ω hδ_τ_le hx
  have hxΩ : x ∈ Ω := (Metric.mem_boundaryStrip_iff.mp hx).1
  have hxd_lt : Metric.boundaryDist Ω x < δ_τ := (Metric.mem_boundaryStrip_iff.mp hx).2
  have hxd_pos : 0 < Metric.boundaryDist Ω x :=
    Metric.boundaryDist_pos_of_isOpen hΩ.isOpen hΩ.compl_nonempty hxΩ
  obtain ⟨hρ_lo, hρ_hi, hg_lo, hg_hi, hΔ_hi⟩ := hstrip x hx₀
  have hρ_pos : 0 < ρ_tilde x := lt_of_lt_of_le (mul_pos hc₁ hxd_pos) hρ_lo
  have hxW : x ∈ W := hclW (subset_closure hx₀)
  have hρ_at : ContDiffAt ℝ 2 ρ_tilde x := hρ_cd.contDiffAt (hW.mem_nhds hxW)
  obtain ⟨hcomp_cd, hlap_eq⟩ := neg_laplacian_rpow_comp hρ_at hρ_pos τ
  have hpow_lo : c₂ ^ (τ - 2) * Metric.boundaryDist Ω x ^ (τ - 2) ≤ ρ_tilde x ^ (τ - 2) := by
    rw [← Real.mul_rpow hc₂.le hxd_pos.le]
    exact Real.rpow_le_rpow_of_nonpos hρ_pos hρ_hi (by linarith)
  have hpow_hi : ρ_tilde x ^ (τ - 2) ≤ c₁ ^ (τ - 2) * Metric.boundaryDist Ω x ^ (τ - 2) := by
    rw [← Real.mul_rpow hc₁.le hxd_pos.le]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos hc₁ hxd_pos) hρ_lo (by linarith)
  have herr_bd : |ρ_tilde x * Δ ρ_tilde x| ≤ (1 / 2) * |τ - 1| * c₃ ^ 2 := by
    have hρ_δ : ρ_tilde x ≤ c₂ * δ_τ := hρ_hi.trans (mul_le_mul_of_nonneg_left hxd_lt.le hc₂.le)
    have hδ_bound : δ_τ ≤ |τ - 1| * c₃ ^ 2 / (2 * (c₂ * M₀ + 1)) := min_le_right _ _
    have hpos_den : 0 < 2 * (c₂ * M₀ + 1) := by positivity
    calc |ρ_tilde x * Δ ρ_tilde x|
        = ρ_tilde x * |Δ ρ_tilde x| := by rw [abs_mul, abs_of_pos hρ_pos]
      _ ≤ (c₂ * δ_τ) * M₀ := mul_le_mul hρ_δ hΔ_hi (abs_nonneg _) (by positivity)
      _ ≤ (c₂ * M₀ + 1) * δ_τ := by nlinarith [hδ_τ_pos]
      _ ≤ (c₂ * M₀ + 1) * (|τ - 1| * c₃ ^ 2 / (2 * (c₂ * M₀ + 1))) :=
          mul_le_mul_of_nonneg_left hδ_bound (by positivity)
      _ = (1 / 2) * |τ - 1| * c₃ ^ 2 := by field_simp [hpos_den.ne']
  have herr_bounds := abs_le.mp herr_bd
  have hg_sq_lo : c₃ ^ 2 ≤ ‖∇ ρ_tilde x‖ ^ 2 := sq_le_sq' (by linarith) hg_lo
  have hg_sq_hi : ‖∇ ρ_tilde x‖ ^ 2 ≤ c₄ ^ 2 := sq_le_sq' (by linarith) hg_hi
  have hc34_sq : c₃ ^ 2 ≤ c₄ ^ 2 := sq_le_sq' (by linarith) hc₃₄
  refine ⟨hcomp_cd, fun hτ_lt ↦ ?_, fun hτ_gt ↦ ?_⟩
  · have h1τ : 0 < 1 - τ := sub_pos.mpr hτ_lt
    have habs_eq : |τ - 1| = 1 - τ := by rw [abs_sub_comm, abs_of_pos h1τ]
    have hbr_lo : (1 / 2) * |τ - 1| * c₃ ^ 2 ≤
        (1 - τ) * ‖∇ ρ_tilde x‖ ^ 2 - ρ_tilde x * Δ ρ_tilde x := by
      rw [habs_eq] at herr_bounds ⊢
      have h1 : (1 - τ) * c₃ ^ 2 ≤ (1 - τ) * ‖∇ ρ_tilde x‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hg_sq_lo h1τ.le
      linarith [herr_bounds.2]
    have hbr_hi : (1 - τ) * ‖∇ ρ_tilde x‖ ^ 2 - ρ_tilde x * Δ ρ_tilde x ≤
        (3 / 2) * |τ - 1| * c₄ ^ 2 := by
      rw [habs_eq] at herr_bounds ⊢
      have h1 : (1 - τ) * ‖∇ ρ_tilde x‖ ^ 2 ≤ (1 - τ) * c₄ ^ 2 :=
        mul_le_mul_of_nonneg_left hg_sq_hi h1τ.le
      have h2 : (1 - τ) * c₃ ^ 2 ≤ (1 - τ) * c₄ ^ 2 :=
        mul_le_mul_of_nonneg_left hc34_sq h1τ.le
      linarith [herr_bounds.1]
    rw [hlap_eq]
    refine ⟨?_, ?_⟩
    · calc α₁ * Metric.boundaryDist Ω x ^ (τ - 2)
          = (τ * (c₂ ^ (τ - 2) * Metric.boundaryDist Ω x ^ (τ - 2))) *
              ((1 / 2) * |τ - 1| * c₃ ^ 2) := by dsimp only [α₁]; ring
        _ ≤ (τ * ρ_tilde x ^ (τ - 2)) *
              ((1 - τ) * ‖∇ ρ_tilde x‖ ^ 2 - ρ_tilde x * Δ ρ_tilde x) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow_lo hτ0.le) hbr_lo
              (by positivity) (mul_nonneg hτ0.le (Real.rpow_nonneg hρ_pos.le _))
        _ = τ * ρ_tilde x ^ (τ - 2) *
              ((1 - τ) * ‖∇ ρ_tilde x‖ ^ 2 - ρ_tilde x * Δ ρ_tilde x) := by ring
    · calc τ * ρ_tilde x ^ (τ - 2) *
              ((1 - τ) * ‖∇ ρ_tilde x‖ ^ 2 - ρ_tilde x * Δ ρ_tilde x)
          = (τ * ρ_tilde x ^ (τ - 2)) *
              ((1 - τ) * ‖∇ ρ_tilde x‖ ^ 2 - ρ_tilde x * Δ ρ_tilde x) := by ring
        _ ≤ (τ * (c₁ ^ (τ - 2) * Metric.boundaryDist Ω x ^ (τ - 2))) *
              ((3 / 2) * |τ - 1| * c₄ ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow_hi hτ0.le) hbr_hi
              (by linarith [show (0 : ℝ) < (1 / 2) * |τ - 1| * c₃ ^ 2 by positivity])
              (mul_nonneg hτ0.le (mul_nonneg (Real.rpow_nonneg hc₁.le _)
                (Real.rpow_nonneg hxd_pos.le _)))
        _ = α₂ * Metric.boundaryDist Ω x ^ (τ - 2) := by dsimp only [α₂]; ring
  · have hτ1' : 0 < τ - 1 := sub_pos.mpr hτ_gt
    have habs_eq : |τ - 1| = τ - 1 := abs_of_pos hτ1'
    have hbr_lo : -((3 / 2) * |τ - 1| * c₄ ^ 2) ≤
        (1 - τ) * ‖∇ ρ_tilde x‖ ^ 2 - ρ_tilde x * Δ ρ_tilde x := by
      rw [habs_eq] at herr_bounds ⊢
      have h1 : (τ - 1) * ‖∇ ρ_tilde x‖ ^ 2 ≤ (τ - 1) * c₄ ^ 2 :=
        mul_le_mul_of_nonneg_left hg_sq_hi hτ1'.le
      have h2 : (τ - 1) * c₃ ^ 2 ≤ (τ - 1) * c₄ ^ 2 :=
        mul_le_mul_of_nonneg_left hc34_sq hτ1'.le
      linarith [herr_bounds.2]
    have hbr_hi : (1 - τ) * ‖∇ ρ_tilde x‖ ^ 2 - ρ_tilde x * Δ ρ_tilde x ≤
        -((1 / 2) * |τ - 1| * c₃ ^ 2) := by
      rw [habs_eq] at herr_bounds ⊢
      have h1 : (τ - 1) * c₃ ^ 2 ≤ (τ - 1) * ‖∇ ρ_tilde x‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hg_sq_lo hτ1'.le
      linarith [herr_bounds.1]
    have hneg_lo : (1 / 2) * |τ - 1| * c₃ ^ 2 ≤
        -((1 - τ) * ‖∇ ρ_tilde x‖ ^ 2 - ρ_tilde x * Δ ρ_tilde x) := by linarith
    have hneg_hi : -((1 - τ) * ‖∇ ρ_tilde x‖ ^ 2 - ρ_tilde x * Δ ρ_tilde x) ≤
        (3 / 2) * |τ - 1| * c₄ ^ 2 := by linarith
    rw [hlap_eq]
    refine ⟨?_, ?_⟩
    · have h1 : τ * ρ_tilde x ^ (τ - 2) *
          (-((1 - τ) * ‖∇ ρ_tilde x‖ ^ 2 - ρ_tilde x * Δ ρ_tilde x)) ≤
          α₂ * Metric.boundaryDist Ω x ^ (τ - 2) := by
        calc τ * ρ_tilde x ^ (τ - 2) *
              (-((1 - τ) * ‖∇ ρ_tilde x‖ ^ 2 - ρ_tilde x * Δ ρ_tilde x))
            = (τ * ρ_tilde x ^ (τ - 2)) *
                (-((1 - τ) * ‖∇ ρ_tilde x‖ ^ 2 - ρ_tilde x * Δ ρ_tilde x)) := by ring
          _ ≤ (τ * (c₁ ^ (τ - 2) * Metric.boundaryDist Ω x ^ (τ - 2))) *
                ((3 / 2) * |τ - 1| * c₄ ^ 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hpow_hi hτ0.le) hneg_hi
                (hneg_lo.trans' (by positivity))
                (mul_nonneg hτ0.le (mul_nonneg (Real.rpow_nonneg hc₁.le _)
                  (Real.rpow_nonneg hxd_pos.le _)))
          _ = α₂ * Metric.boundaryDist Ω x ^ (τ - 2) := by dsimp only [α₂]; ring
      calc -α₂ * Metric.boundaryDist Ω x ^ (τ - 2)
          = -(α₂ * Metric.boundaryDist Ω x ^ (τ - 2)) := by ring
        _ ≤ -(τ * ρ_tilde x ^ (τ - 2) *
              (-((1 - τ) * ‖∇ ρ_tilde x‖ ^ 2 - ρ_tilde x * Δ ρ_tilde x))) := neg_le_neg h1
        _ = τ * ρ_tilde x ^ (τ - 2) *
              ((1 - τ) * ‖∇ ρ_tilde x‖ ^ 2 - ρ_tilde x * Δ ρ_tilde x) := by ring
    · have h2 : α₁ * Metric.boundaryDist Ω x ^ (τ - 2) ≤
          τ * ρ_tilde x ^ (τ - 2) *
            (-((1 - τ) * ‖∇ ρ_tilde x‖ ^ 2 - ρ_tilde x * Δ ρ_tilde x)) := by
        calc α₁ * Metric.boundaryDist Ω x ^ (τ - 2)
            = (τ * (c₂ ^ (τ - 2) * Metric.boundaryDist Ω x ^ (τ - 2))) *
                ((1 / 2) * |τ - 1| * c₃ ^ 2) := by dsimp only [α₁]; ring
          _ ≤ (τ * ρ_tilde x ^ (τ - 2)) *
                (-((1 - τ) * ‖∇ ρ_tilde x‖ ^ 2 - ρ_tilde x * Δ ρ_tilde x)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hpow_lo hτ0.le) hneg_lo
                (by positivity) (mul_nonneg hτ0.le (Real.rpow_nonneg hρ_pos.le _))
          _ = τ * ρ_tilde x ^ (τ - 2) *
                (-((1 - τ) * ‖∇ ρ_tilde x‖ ^ 2 - ρ_tilde x * Δ ρ_tilde x)) := by ring
      calc τ * ρ_tilde x ^ (τ - 2) *
            ((1 - τ) * ‖∇ ρ_tilde x‖ ^ 2 - ρ_tilde x * Δ ρ_tilde x)
          = -(τ * ρ_tilde x ^ (τ - 2) *
              (-((1 - τ) * ‖∇ ρ_tilde x‖ ^ 2 - ρ_tilde x * Δ ρ_tilde x))) := by ring
        _ ≤ -(α₁ * Metric.boundaryDist Ω x ^ (τ - 2)) := neg_le_neg h2
        _ = -α₁ * Metric.boundaryDist Ω x ^ (τ - 2) := by ring

/-- **Collar logarithmic barrier calculus** on a bounded `C²` domain `Ω ⊆ ℝ^N` (`1 ≤ N`):
using a `C²` collar defining function `ρ_tilde`, on a sufficiently narrow boundary strip
`Metric.boundaryStrip Ω δ₁` the function `ρ_tilde(x) * log (1 / ρ_tilde(x))` is strictly positive
and `C²`, and satisfies two-sided supersolution bounds
`α₁ * (Metric.boundaryDist Ω x)⁻¹ ≤ -Δ (fun y ↦ ρ_tilde y * Real.log (1 / ρ_tilde y)) x` and
`-Δ (fun y ↦ ρ_tilde y * Real.log (1 / ρ_tilde y)) x ≤ α₂ * (Metric.boundaryDist Ω x)⁻¹`. -/
theorem IsC2Domain.exists_collar_log_barrier {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω) :
    ∃ (δ₀ : ℝ) (W : Set (EuclideanSpace ℝ (Fin N)))
      (ρ_tilde : EuclideanSpace ℝ (Fin N) → ℝ)
      (c₁ c₂ c₃ c₄ M₀ δ₁ α₁ α₂ : ℝ),
      0 < δ₀ ∧ IsOpen W ∧ frontier Ω ⊆ W ∧
      closure (Metric.boundaryStrip Ω δ₀) ⊆ W ∧
      ContDiffOn ℝ 2 ρ_tilde W ∧
      (∀ x ∈ frontier Ω, ρ_tilde x = 0) ∧
      0 < c₁ ∧ c₁ ≤ c₂ ∧ 0 < c₃ ∧ c₃ ≤ c₄ ∧ 0 ≤ M₀ ∧
      (∀ x ∈ Metric.boundaryStrip Ω δ₀,
        c₁ * Metric.boundaryDist Ω x ≤ ρ_tilde x ∧
        ρ_tilde x ≤ c₂ * Metric.boundaryDist Ω x ∧
        c₃ ≤ ‖∇ ρ_tilde x‖ ∧
        ‖∇ ρ_tilde x‖ ≤ c₄ ∧
        |Δ ρ_tilde x| ≤ M₀) ∧
      δ₁ ∈ Set.Ioc 0 δ₀ ∧
      0 < α₁ ∧ α₁ ≤ α₂ ∧
      ∀ x ∈ Metric.boundaryStrip Ω δ₁,
        0 < ρ_tilde x * Real.log (1 / ρ_tilde x) ∧
        ContDiffAt ℝ 2 (fun y ↦ ρ_tilde y * Real.log (1 / ρ_tilde y)) x ∧
        α₁ * (Metric.boundaryDist Ω x)⁻¹ ≤
          -Δ (fun y ↦ ρ_tilde y * Real.log (1 / ρ_tilde y)) x ∧
        -Δ (fun y ↦ ρ_tilde y * Real.log (1 / ρ_tilde y)) x ≤
          α₂ * (Metric.boundaryDist Ω x)⁻¹ := by
  obtain ⟨δ₀, W, ρ_tilde, c₁, c₂, c₃, c₄, M₀, hδ₀, hW, hfrW, hclW, hρ_cd, hρ_fr,
    hc₁, hc₁₂, hc₃, hc₃₄, hM₀, hstrip⟩ := hΩ.exists_collarDefiningFunction
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  have hc₄ : 0 < c₄ := hc₃.trans_le hc₃₄
  let δ₁ : ℝ := min δ₀ (min (1 / (c₂ + 1)) (c₃ ^ 4 / (36 * c₂ * (M₀ + 1) ^ 2)))
  have hδ₁_pos : 0 < δ₁ := lt_min hδ₀ (lt_min (by positivity) (by positivity))
  have hδ₁_le : δ₁ ≤ δ₀ := min_le_left _ _
  let α₁ : ℝ := c₃ ^ 2 / (2 * c₂)
  let α₂ : ℝ := 3 * c₄ ^ 2 / (2 * c₁)
  have hα₁_pos : 0 < α₁ := by positivity
  have hα₁₂ : α₁ ≤ α₂ := by
    have hc34_sq : c₃ ^ 2 ≤ c₄ ^ 2 := sq_le_sq' (by linarith) hc₃₄
    dsimp only [α₁, α₂]
    calc c₃ ^ 2 / (2 * c₂) ≤ c₄ ^ 2 / (2 * c₁) :=
          div_le_div₀ (sq_nonneg c₄) hc34_sq (by positivity) (by linarith)
      _ ≤ 3 * c₄ ^ 2 / (2 * c₁) := by
          have : 0 ≤ c₄ ^ 2 / (2 * c₁) := by positivity
          linarith [show 3 * c₄ ^ 2 / (2 * c₁) = 3 * (c₄ ^ 2 / (2 * c₁)) by ring]
  refine ⟨δ₀, W, ρ_tilde, c₁, c₂, c₃, c₄, M₀, δ₁, α₁, α₂,
    hδ₀, hW, hfrW, hclW, hρ_cd, hρ_fr, hc₁, hc₁₂, hc₃, hc₃₄, hM₀, hstrip,
    ⟨hδ₁_pos, hδ₁_le⟩, hα₁_pos, hα₁₂, fun x hx ↦ ?_⟩
  have hx₀ : x ∈ Metric.boundaryStrip Ω δ₀ := Metric.boundaryStrip_mono_right Ω hδ₁_le hx
  have hxΩ : x ∈ Ω := (Metric.mem_boundaryStrip_iff.mp hx).1
  have hxd_lt : Metric.boundaryDist Ω x < δ₁ := (Metric.mem_boundaryStrip_iff.mp hx).2
  have hxd_pos : 0 < Metric.boundaryDist Ω x :=
    Metric.boundaryDist_pos_of_isOpen hΩ.isOpen hΩ.compl_nonempty hxΩ
  obtain ⟨hρ_lo, hρ_hi, hg_lo, hg_hi, hΔ_hi⟩ := hstrip x hx₀
  have hρ_pos : 0 < ρ_tilde x := lt_of_lt_of_le (mul_pos hc₁ hxd_pos) hρ_lo
  have hρ_lt1 : ρ_tilde x < 1 := by
    have h1 : δ₁ ≤ 1 / (c₂ + 1) := (min_le_right _ _).trans (min_le_left _ _)
    calc ρ_tilde x ≤ c₂ * Metric.boundaryDist Ω x := hρ_hi
      _ < c₂ * δ₁ := mul_lt_mul_of_pos_left hxd_lt hc₂
      _ ≤ c₂ * (1 / (c₂ + 1)) := mul_le_mul_of_nonneg_left h1 hc₂.le
      _ < 1 := by rw [mul_one_div, div_lt_one (by linarith)]; linarith
  have hlog_pos : 0 < Real.log (1 / ρ_tilde x) :=
    Real.log_pos ((one_lt_div hρ_pos).mpr hρ_lt1)
  have hxW : x ∈ W := hclW (subset_closure hx₀)
  have hρ_at : ContDiffAt ℝ 2 ρ_tilde x := hρ_cd.contDiffAt (hW.mem_nhds hxW)
  obtain ⟨hcomp_cd, hlap_eq⟩ := neg_laplacian_mul_log_inv_comp hρ_at hρ_pos
  have herr_bd : |ρ_tilde x * (Real.log (1 / ρ_tilde x) - 1) * Δ ρ_tilde x| ≤ (1 / 2) * c₃ ^ 2 := by
    have hρ_δ : ρ_tilde x ≤ c₂ * δ₁ := hρ_hi.trans (mul_le_mul_of_nonneg_left hxd_lt.le hc₂.le)
    have hsqrt_le : Real.sqrt (ρ_tilde x) ≤ c₃ ^ 2 / (6 * (M₀ + 1)) := by
      have h2 : δ₁ ≤ c₃ ^ 4 / (36 * c₂ * (M₀ + 1) ^ 2) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hsq : ρ_tilde x ≤ (c₃ ^ 2 / (6 * (M₀ + 1))) ^ 2 := by
        calc ρ_tilde x ≤ c₂ * δ₁ := hρ_δ
          _ ≤ c₂ * (c₃ ^ 4 / (36 * c₂ * (M₀ + 1) ^ 2)) := mul_le_mul_of_nonneg_left h2 hc₂.le
          _ = (c₃ ^ 2 / (6 * (M₀ + 1))) ^ 2 := by field_simp [hc₂.ne']; ring
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    calc |ρ_tilde x * (Real.log (1 / ρ_tilde x) - 1) * Δ ρ_tilde x|
        = (ρ_tilde x * |Real.log (1 / ρ_tilde x) - 1|) * |Δ ρ_tilde x| := by
          rw [abs_mul, abs_mul, abs_of_pos hρ_pos]
      _ ≤ (3 * Real.sqrt (ρ_tilde x)) * (M₀ + 1) :=
          mul_le_mul (mul_abs_log_inv_sub_one_le_three_sqrt hρ_pos hρ_lt1.le)
            (by linarith) (abs_nonneg _) (by positivity)
      _ ≤ (3 * (c₃ ^ 2 / (6 * (M₀ + 1)))) * (M₀ + 1) := by gcongr
      _ = (1 / 2) * c₃ ^ 2 := by field_simp [show (M₀ + 1 : ℝ) ≠ 0 by linarith]; ring
  have herr_bounds := abs_le.mp herr_bd
  have hg_sq_lo : c₃ ^ 2 ≤ ‖∇ ρ_tilde x‖ ^ 2 := sq_le_sq' (by linarith) hg_lo
  have hg_sq_hi : ‖∇ ρ_tilde x‖ ^ 2 ≤ c₄ ^ 2 := sq_le_sq' (by linarith) hg_hi
  have hc34_sq : c₃ ^ 2 ≤ c₄ ^ 2 := sq_le_sq' (by linarith) hc₃₄
  have hinv_lo : (c₂ * Metric.boundaryDist Ω x)⁻¹ ≤ (ρ_tilde x)⁻¹ :=
    inv_anti₀ hρ_pos hρ_hi
  have hinv_hi : (ρ_tilde x)⁻¹ ≤ (c₁ * Metric.boundaryDist Ω x)⁻¹ :=
    inv_anti₀ (mul_pos hc₁ hxd_pos) hρ_lo
  refine ⟨mul_pos hρ_pos hlog_pos, hcomp_cd, ?_, ?_⟩
  · rw [hlap_eq]
    calc α₁ * (Metric.boundaryDist Ω x)⁻¹
        = (c₂ * Metric.boundaryDist Ω x)⁻¹ * ((1 / 2) * c₃ ^ 2) := by
          dsimp only [α₁]; rw [mul_inv]; ring
      _ ≤ (ρ_tilde x)⁻¹ *
            (‖∇ ρ_tilde x‖ ^ 2 - ρ_tilde x * (Real.log (1 / ρ_tilde x) - 1) * Δ ρ_tilde x) :=
          mul_le_mul hinv_lo (by linarith) (by positivity) (inv_nonneg.mpr hρ_pos.le)
  · rw [hlap_eq]
    calc (ρ_tilde x)⁻¹ *
            (‖∇ ρ_tilde x‖ ^ 2 - ρ_tilde x * (Real.log (1 / ρ_tilde x) - 1) * Δ ρ_tilde x)
        ≤ (c₁ * Metric.boundaryDist Ω x)⁻¹ * ((3 / 2) * c₄ ^ 2) :=
          mul_le_mul hinv_hi (by linarith)
            (by linarith [show (0 : ℝ) < (1 / 2) * c₃ ^ 2 by positivity])
            (inv_nonneg.mpr (mul_pos hc₁ hxd_pos).le)
      _ = α₂ * (Metric.boundaryDist Ω x)⁻¹ := by
          dsimp only [α₂]; rw [mul_inv]; ring

end CollarBarriers

/-! ### 2. Boundary-strip linear volume bound and distance integrability -/

section StripIntegrability

private def coordBox {N : ℕ} (hN : 1 ≤ N) (a R : ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {y | y ⟨0, hN⟩ ∈ Set.Ioo 0 a ∧ ∀ j : Fin N, j ≠ ⟨0, hN⟩ → y j ∈ Set.Ioo (-R) R}

private lemma measurableSet_coordBox {N : ℕ} (hN : 1 ≤ N) (a R : ℝ) :
    MeasurableSet (coordBox hN a R) := by
  have heq : coordBox hN a R =
      (fun y : EuclideanSpace ℝ (Fin N) ↦ y ⟨0, hN⟩) ⁻¹' Set.Ioo 0 a ∩
        ⋂ (j : Fin N) (_ : j ≠ ⟨0, hN⟩),
          (fun y : EuclideanSpace ℝ (Fin N) ↦ y j) ⁻¹' Set.Ioo (-R) R := by
    ext y; simp [coordBox]
  rw [heq]
  refine (measurableSet_Ioo.preimage
    (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) (⟨0, hN⟩ : Fin N)).measurable).inter ?_
  refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_
  exact measurableSet_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) j).measurable

private lemma volume_coordBox_eq {N : ℕ} (hN : 1 ≤ N) {a R : ℝ} (hR : 0 < R) :
    volume (coordBox hN a R) = ENNReal.ofReal a * ENNReal.ofReal ((2 * R) ^ (N - 1)) := by
  let i₀ : Fin N := ⟨0, hN⟩
  let I : Fin N → Set ℝ := fun j ↦ if j = i₀ then Set.Ioo 0 a else Set.Ioo (-R) R
  have hpre_box : WithLp.ofLp ⁻¹' (Set.univ.pi I) = coordBox hN a R := by
    ext y
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, coordBox,
      Set.mem_ofPred_eq]
    constructor
    · intro hy
      refine ⟨?_, fun j hj ↦ ?_⟩
      · have h0 := hy i₀
        simp only [I, i₀, ↓reduceIte] at h0
        exact h0
      · have hj' := hy j
        simp only [I, i₀, hj, ↓reduceIte] at hj'
        exact hj'
    · rintro ⟨hy0, hyj⟩ j
      by_cases hj : j = i₀
      · subst hj
        simp only [I, i₀, ↓reduceIte]
        exact hy0
      · simp only [I, i₀, hj, ↓reduceIte]
        exact hyj j hj
  have hmp := PiLp.volume_preserving_ofLp (Fin N)
  have hI_meas : MeasurableSet (Set.univ.pi I) := by
    refine MeasurableSet.univ_pi fun j ↦ ?_
    by_cases hj : j = i₀ <;> simp [I, hj, measurableSet_Ioo]
  have hvol_eq : volume (coordBox hN a R) = volume (Set.univ.pi I) := by
    rw [← hpre_box, hmp.measure_preimage hI_meas.nullMeasurableSet]
  rw [hvol_eq, MeasureTheory.volume_pi_pi,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have h0 : volume (I i₀) = ENNReal.ofReal a := by
    simp [I, Real.volume_Ioo, sub_zero]
  have herase : ∀ j ∈ Finset.univ.erase i₀,
      volume (I j) = ENNReal.ofReal (2 * R) := by
    intro j hj
    have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
    simp only [I, hne, ↓reduceIte, Real.volume_Ioo]
    congr 1; ring
  rw [h0, Finset.prod_congr rfl herase, Finset.prod_const, Finset.card_erase_of_mem
    (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity)]

private lemma exists_chart_det_upper_bound {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (c : C2AlphaChart hN Ω 0) :
    ∃ J > 0, ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) c.ρ,
      |(fderiv ℝ c.Ψ y).det| ≤ J := by
  have hcont : ContinuousOn (fun y ↦ |(fderiv ℝ c.Ψ y).det|) (Metric.closedBall 0 c.ρ) := by
    have hfd : ContinuousOn (fderiv ℝ c.Ψ) (Metric.ball 0 (2 * c.ρ)) :=
      c.hΨ_cd.continuousOn_fderiv_of_isOpen Metric.isOpen_ball one_le_two
    exact ContinuousLinearMap.continuous_det.abs.comp_continuousOn
      (hfd.mono (Metric.closedBall_subset_ball (by linarith [c.hρ])))
  obtain ⟨M, hM⟩ := (isCompact_closedBall 0 c.ρ).exists_bound_of_continuousOn hcont
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun y hy ↦ ?_⟩
  have h := hM y hy
  rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)] at h
  exact h.trans (le_max_left _ _)

private lemma exists_fine_c2_chart_cover {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω) :
    ∃ (k : ℕ) (charts : Fin k → C2AlphaChart hN Ω 0) (δ_int : ℝ),
      0 < δ_int ∧
      frontier Ω ⊆ ⋃ i, (charts i).subDomain ((charts i).ρ / (2 * (N : ℝ))) ∧
      ∀ x ∈ closure Ω, x ∉ ⋃ i, (charts i).subDomain ((charts i).ρ / (2 * (N : ℝ))) →
        Metric.closedBall x (2 * δ_int) ⊆ Ω := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hC2a : IsC2AlphaDomain hN Ω 0 := hΩ.isC2AlphaDomain_zero
  have hchart : ∀ x : frontier Ω, ∃ c : C2AlphaChart hN Ω 0, c.x₀ = x.1 :=
    fun x ↦ exists_c2AlphaChart hC2a x.2
  choose ch hch using hchart
  have hcover : frontier Ω ⊆
      ⋃ x : frontier Ω, (ch x).subDomain ((ch x).ρ / (2 * (N : ℝ))) := by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
    have hr : (0 : ℝ) < (ch ⟨x, hx⟩).ρ / (2 * (N : ℝ)) :=
      div_pos (ch ⟨x, hx⟩).hρ (by positivity)
    have hmem := (ch ⟨x, hx⟩).mem_subDomain_self hr
    rwa [hch ⟨x, hx⟩] at hmem
  obtain ⟨t, ht⟩ := hΩ.isCompact_frontier.elim_finite_subcover
    (fun x : frontier Ω ↦ (ch x).subDomain ((ch x).ρ / (2 * (N : ℝ))))
    (fun x ↦ (ch x).isOpen_subDomain _) hcover
  let e : Fin (Fintype.card ↥t) ≃ ↥t := (Fintype.equivFin ↥t).symm
  let k : ℕ := Fintype.card ↥t
  let charts : Fin k → C2AlphaChart hN Ω 0 := fun i ↦ ch (e i).1
  have hfr_sub : frontier Ω ⊆ ⋃ i, (charts i).subDomain ((charts i).ρ / (2 * (N : ℝ))) := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (ht hx)
    refine mem_iUnion.mpr ⟨e.symm ⟨y, hy⟩, ?_⟩
    simpa only [charts, Equiv.apply_symm_apply] using hxy
  let W_cov : Set (EuclideanSpace ℝ (Fin N)) :=
    ⋃ i, (charts i).subDomain ((charts i).ρ / (2 * (N : ℝ)))
  have hW_open : IsOpen W_cov := isOpen_iUnion fun i ↦ (charts i).isOpen_subDomain _
  let K_int : Set (EuclideanSpace ℝ (Fin N)) := closure Ω \ W_cov
  have hK_cpt : IsCompact K_int := hΩ.isCompact_closure.diff hW_open
  have hK_sub : K_int ⊆ Ω := fun x hx ↦ by
    by_contra hxΩ
    exact hx.2 (hfr_sub (by rw [frontier, hΩ.isOpen.interior_eq]; exact ⟨hx.1, hxΩ⟩))
  by_cases hKne : K_int.Nonempty
  · obtain ⟨r, hr, hrsub⟩ := hK_cpt.exists_thickening_subset_open hΩ.isOpen hK_sub
    refine ⟨k, charts, r / 4, by positivity, hfr_sub, fun x hx hnot z hz ↦ hrsub ?_⟩
    rw [Metric.mem_thickening_iff]
    exact ⟨x, ⟨hx, hnot⟩, (Metric.mem_closedBall.mp hz).trans_lt (by linarith)⟩
  · rw [not_nonempty_iff_eq_empty] at hKne
    exact ⟨k, charts, 1, zero_lt_one, hfr_sub, fun x hx hnot ↦
      False.elim (by have : x ∈ K_int := ⟨hx, hnot⟩; rw [hKne] at this; exact this)⟩

/-- **Linear boundary-strip volume bound** on a bounded `C²` domain `Ω ⊆ ℝ^N` (`1 ≤ N`):
there exists `C_strip > 0` such that `volume.real (Metric.boundaryStrip Ω δ) ≤ C_strip * δ`
for all `δ > 0`. -/
theorem IsC2Domain.exists_volume_real_boundaryStrip_le {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω) :
    ∃ C_strip > 0, ∀ {δ : ℝ}, 0 < δ →
      volume.real (Metric.boundaryStrip Ω δ) ≤ C_strip * δ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  obtain ⟨k, charts, δ_int, hδ_int, _, hint_sub⟩ := exists_fine_c2_chart_cover hΩ
  let r_chart : Fin k → ℝ := fun i ↦ (charts i).ρ / (2 * (N : ℝ))
  have hr_pos : ∀ i, 0 < r_chart i := fun i ↦ div_pos (charts i).hρ (by positivity)
  have hr_le : ∀ i, r_chart i ≤ (charts i).ρ / 2 := fun i ↦ by
    dsimp only [r_chart]
    exact div_le_div_of_nonneg_left (charts i).hρ.le zero_lt_two (by linarith)
  have hchart_data : ∀ i : Fin k, ∃ (η_i J_i : ℝ), 0 < η_i ∧ 0 < J_i ∧
      Metric.thickening η_i (closure ((charts i).subDomain (r_chart i))) ⊆ (charts i).U ∧
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (charts i).ρ,
        |(fderiv ℝ (charts i).Ψ y).det| ≤ J_i := by
    intro i
    set c := charts i
    have hsub_im : c.subDomain (r_chart i) ⊆ c.Ψ '' Metric.closedBall 0 (r_chart i) := fun z hz ↦
      ⟨c.Φ z, Metric.ball_subset_closedBall (c.mapsTo_Φ_subDomain (r_chart i) hz),
        c.hLeft (c.subDomain_subset (r_chart i) hz)⟩
    have hcomp_im : IsCompact (c.Ψ '' Metric.closedBall 0 (r_chart i)) :=
      (isCompact_closedBall 0 (r_chart i)).image_of_continuousOn
        (c.hΨ_cd.continuousOn.mono
          (Metric.closedBall_subset_ball ((hr_le i).trans_lt (by linarith [c.hρ]))))
    have hcl_im : closure (c.subDomain (r_chart i)) ⊆ c.Ψ '' Metric.closedBall 0 (r_chart i) :=
      closure_minimal hsub_im hcomp_im.isClosed
    have hcl_cpt : IsCompact (closure (c.subDomain (r_chart i))) :=
      hcomp_im.of_isClosed_subset isClosed_closure hcl_im
    have hcl_U : closure (c.subDomain (r_chart i)) ⊆ c.U := fun z hz ↦ by
      obtain ⟨y, hy_cb, rfl⟩ := hcl_im hz
      exact c.hΨ_maps
        (Metric.closedBall_subset_ball ((hr_le i).trans_lt (by linarith [c.hρ])) hy_cb)
    obtain ⟨η_i, hη_pos, hη_sub⟩ := hcl_cpt.exists_thickening_subset_open c.hU hcl_U
    obtain ⟨J_i, hJ_pos, hJ_bd⟩ := exists_chart_det_upper_bound c
    exact ⟨η_i, J_i, hη_pos, hJ_pos, hη_sub, hJ_bd⟩
  choose η_arr J_arr hη_pos hJ_pos hη_sub hJ_bd using hchart_data
  have hk_ne : Nonempty (Fin k) := ⟨⟨0, by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    obtain ⟨x₀, hx₀⟩ := hΩ.frontier_nonempty
    have hnot : x₀ ∉ ⋃ i : Fin k, (charts i).subDomain (r_chart i) := by
      simp [hk_eq]
    have hcb := hint_sub x₀ (frontier_subset_closure hx₀) hnot
    have hx₀Ω : x₀ ∈ Ω := hcb (Metric.mem_closedBall_self (by positivity))
    exact hx₀.2 (by rwa [hΩ.isOpen.interior_eq])⟩⟩
  let δ_small : ℝ := min δ_int
    (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hk_ne)
      fun i ↦ min (η_arr i) (r_chart i / (charts i).M))
  have hδ_small_pos : 0 < δ_small := by
    refine lt_min hδ_int ?_
    rw [Finset.lt_inf'_iff]
    intro i _
    exact lt_min (hη_pos i) (div_pos (hr_pos i) (by linarith [(charts i).hM]))
  let C_charts : ℝ := ∑ i : Fin k, J_arr i * (charts i).M * (charts i).ρ ^ (N - 1)
  have hC_charts_nn : 0 ≤ C_charts := Finset.sum_nonneg fun i _ ↦ by
    have := (charts i).hρ
    have := (charts i).hM
    have := hJ_pos i
    positivity
  have hΩ_vol_ne_top : volume Ω ≠ ⊤ := hΩ.isBounded.measure_lt_top.ne
  let C_strip : ℝ := max C_charts (volume.real Ω / δ_small) + 1
  have hC_strip_pos : 0 < C_strip := by
    have : 0 ≤ max C_charts (volume.real Ω / δ_small) := le_max_of_le_left hC_charts_nn
    linarith
  refine ⟨C_strip, hC_strip_pos, fun {δ} hδ ↦ ?_⟩
  by_cases hδ_le : δ ≤ δ_small
  · have hcov : Metric.boundaryStrip Ω δ ⊆
        ⋃ i : Fin k, Metric.boundaryStrip Ω δ ∩ (charts i).subDomain (r_chart i) := by
      intro x hx
      by_contra hnot
      have hnot_cov : x ∉ ⋃ i : Fin k, (charts i).subDomain ((charts i).ρ / (2 * (N : ℝ))) := by
        intro hx_cov
        obtain ⟨i, hi⟩ := mem_iUnion.mp hx_cov
        exact hnot (mem_iUnion.mpr ⟨i, hx, hi⟩)
      have hcb := hint_sub x (subset_closure (Metric.mem_boundaryStrip_iff.mp hx).1) hnot_cov
      have hxΩ : x ∈ Ω := (Metric.mem_boundaryStrip_iff.mp hx).1
      have hd_ge : 2 * δ_int ≤ Metric.boundaryDist Ω x := by
        rw [Metric.boundaryDist_eq_infDist_frontier hΩ.ne_univ hxΩ,
          Metric.le_infDist hΩ.frontier_nonempty]
        intro p hp
        have hp_not_cb : p ∉ Metric.closedBall x (2 * δ_int) := fun hp_cb ↦
          hp.2 (by rw [hΩ.isOpen.interior_eq]; exact hcb hp_cb)
        rw [Metric.mem_closedBall, not_le] at hp_not_cb
        exact (dist_comm p x) ▸ hp_not_cb.le
      have h1 : δ ≤ δ_int := hδ_le.trans (min_le_left _ _)
      linarith [(Metric.mem_boundaryStrip_iff.mp hx).2]
    have hpiece : ∀ i : Fin k,
        volume (Metric.boundaryStrip Ω δ ∩ (charts i).subDomain (r_chart i)) ≤
          ENNReal.ofReal (J_arr i * (charts i).M * (charts i).ρ ^ (N - 1) * δ) := by
      intro i
      set c := charts i
      let R_i : ℝ := r_chart i
      have hR_i_pos : 0 < R_i := hr_pos i
      let B : Set (EuclideanSpace ℝ (Fin N)) := coordBox hN (c.M * δ) R_i
      have hδ_chart : δ ≤ min (η_arr i) (R_i / c.M) :=
        (hδ_le.trans (min_le_right _ _)).trans (Finset.inf'_le _ (Finset.mem_univ i))
      have hMδ_le_R : c.M * δ ≤ R_i := by
        have h1 : δ ≤ R_i / c.M := hδ_chart.trans (min_le_right _ _)
        rw [le_div_iff₀ (by linarith [c.hM])] at h1
        linarith
      have hB_sub_ball : B ⊆ Metric.ball 0 c.ρ := by
        intro y hy
        rw [Metric.mem_ball, dist_zero_right]
        have hcoord : ∀ j : Fin N, |y j| ≤ R_i := fun j ↦ by
          by_cases hj : j = ⟨0, hN⟩
          · subst hj
            rw [abs_of_pos hy.1.1]
            exact hy.1.2.le.trans hMδ_le_R
          · exact (abs_lt.mpr (hy.2 j hj)).le
        have hsq : ‖y‖ ^ 2 ≤ ((N : ℝ) * R_i) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          calc ∑ j : Fin N, ‖y j‖ ^ 2
              ≤ ∑ _j : Fin N, R_i ^ 2 :=
                Finset.sum_le_sum fun j _ ↦ by
                  rw [Real.norm_eq_abs, sq_abs]
                  exact sq_le_sq' (neg_le_of_abs_le (hcoord j)) (le_of_abs_le (hcoord j))
            _ = (N : ℝ) * R_i ^ 2 := by simp
            _ ≤ ((N : ℝ) * R_i) ^ 2 := by
                have hN1 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
                calc (N : ℝ) * R_i ^ 2 ≤ (N : ℝ) ^ 2 * R_i ^ 2 :=
                      mul_le_mul_of_nonneg_right hN1 (sq_nonneg _)
                  _ = ((N : ℝ) * R_i) ^ 2 := by ring
        have hNR_nn : 0 ≤ (N : ℝ) * R_i := mul_nonneg hN_pos.le hR_i_pos.le
        have hnorm_le : ‖y‖ ≤ (N : ℝ) * R_i := by
          nlinarith [norm_nonneg y]
        calc ‖y‖ ≤ (N : ℝ) * R_i := hnorm_le
          _ = c.ρ / 2 := by dsimp only [R_i, r_chart]; field_simp [hN_pos.ne']; ring
          _ < c.ρ := half_lt_self c.hρ
      have hsub_im : Metric.boundaryStrip Ω δ ∩ c.subDomain R_i ⊆ c.Ψ '' B := by
        intro x ⟨hx_strip, hx_sub⟩
        have hxΩ : x ∈ Ω := (Metric.mem_boundaryStrip_iff.mp hx_strip).1
        have hxd_lt : Metric.boundaryDist Ω x < δ := (Metric.mem_boundaryStrip_iff.mp hx_strip).2
        have hxU : x ∈ c.U := c.subDomain_subset R_i hx_sub
        refine ⟨c.Φ x, ⟨⟨(c.hmem x hxU).mp hxΩ, ?_⟩, fun j _ ↦ ?_⟩, c.hLeft hxU⟩
        · have hdist_eq : Metric.boundaryDist Ω x = Metric.infDist x (frontier Ω) :=
            Metric.boundaryDist_eq_infDist_frontier hΩ.ne_univ hxΩ
          rw [hdist_eq] at hxd_lt
          obtain ⟨p, hp_fr, hxp_lt⟩ := (Metric.infDist_lt_iff hΩ.frontier_nonempty).mp hxd_lt
          have hp_thick : p ∈ Metric.thickening (η_arr i) (closure (c.subDomain R_i)) := by
            rw [Metric.mem_thickening_iff]
            exact ⟨x, subset_closure hx_sub,
              (dist_comm p x).trans_lt (hxp_lt.trans_le (hδ_chart.trans (min_le_left _ _)))⟩
          have hpU : p ∈ c.U := hη_sub i hp_thick
          have hp0 : c.Φ p ⟨0, hN⟩ = 0 := (c.mem_frontier_iff_Φ_eq_zero hΩ.isOpen hpU).mp hp_fr
          have hlip := c.hΦ_lip.dist_le_mul x hxU p hpU
          rw [Real.coe_toNNReal c.M (by linarith [c.hM])] at hlip
          calc c.Φ x ⟨0, hN⟩
              ≤ |c.Φ x ⟨0, hN⟩ - c.Φ p ⟨0, hN⟩| := by rw [hp0, sub_zero]; exact le_abs_self _
            _ ≤ dist (c.Φ x) (c.Φ p) := PiLp.dist_apply_le (c.Φ x) (c.Φ p) ⟨0, hN⟩
            _ ≤ c.M * dist x p := hlip
            _ < c.M * δ := mul_lt_mul_of_pos_left hxp_lt (by linarith [c.hM])
        · have hΦ_ball : c.Φ x ∈ Metric.ball 0 R_i := c.mapsTo_Φ_subDomain R_i hx_sub
          have hnorm : ‖c.Φ x‖ < R_i := by simpa [Metric.mem_ball, dist_zero_right] using hΦ_ball
          exact Set.mem_Ioo.mpr (abs_lt.mp ((PiLp.norm_apply_le (c.Φ x) j).trans_lt hnorm))
      have hjac := MeasureTheory.addHaar_image_le_lintegral_abs_det_fderiv volume
        (measurableSet_coordBox hN (c.M * δ) R_i)
        (fun y hy ↦ ((c.hΨ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds
          (Metric.ball_subset_ball (by linarith [c.hρ]) (hB_sub_ball hy)))).differentiableAt
          two_ne_zero).hasFDerivAt.hasFDerivWithinAt)
      have hlint_le : (∫⁻ y in B, ENNReal.ofReal |(fderiv ℝ c.Ψ y).det| ∂volume) ≤
          ENNReal.ofReal (J_arr i) * volume B := by
        calc (∫⁻ y in B, ENNReal.ofReal |(fderiv ℝ c.Ψ y).det| ∂volume)
            ≤ ∫⁻ _ in B, ENNReal.ofReal (J_arr i) ∂volume :=
              setLIntegral_mono' (measurableSet_coordBox hN (c.M * δ) R_i) fun y hy ↦
                ENNReal.ofReal_le_ofReal
                  (hJ_bd i y (Metric.ball_subset_closedBall (hB_sub_ball hy)))
          _ = ENNReal.ofReal (J_arr i) * volume B := setLIntegral_const B _
      have h2R_le : (2 * R_i) ^ (N - 1) ≤ c.ρ ^ (N - 1) := by
        have h2R_eq : 2 * R_i = c.ρ / (N : ℝ) := by
          dsimp only [R_i, r_chart]; field_simp [hN_pos.ne']; ring
        rw [h2R_eq]
        exact pow_le_pow_left₀ (div_nonneg c.hρ.le hN_pos.le) (div_le_self c.hρ.le hN_ge1) _
      have hcM_nn : 0 ≤ c.M := by linarith [c.hM]
      have hcρ_nn : 0 ≤ c.ρ := c.hρ.le
      calc volume (Metric.boundaryStrip Ω δ ∩ c.subDomain R_i)
          ≤ volume (c.Ψ '' B) := measure_mono hsub_im
        _ ≤ ∫⁻ y in B, ENNReal.ofReal |(fderiv ℝ c.Ψ y).det| ∂volume := hjac
        _ ≤ ENNReal.ofReal (J_arr i) * volume B := hlint_le
        _ = ENNReal.ofReal (J_arr i) *
              (ENNReal.ofReal (c.M * δ) * ENNReal.ofReal ((2 * R_i) ^ (N - 1))) := by
            rw [volume_coordBox_eq hN hR_i_pos]
        _ ≤ ENNReal.ofReal (J_arr i) *
              (ENNReal.ofReal (c.M * δ) * ENNReal.ofReal (c.ρ ^ (N - 1))) := by
            gcongr
        _ = ENNReal.ofReal (J_arr i * c.M * c.ρ ^ (N - 1) * δ) := by
            rw [← ENNReal.ofReal_mul (mul_nonneg hcM_nn hδ.le),
              ← ENNReal.ofReal_mul (hJ_pos i).le]
            congr 1; ring
    have hvol_le : volume (Metric.boundaryStrip Ω δ) ≤ ENNReal.ofReal (C_charts * δ) := by
      calc volume (Metric.boundaryStrip Ω δ)
          ≤ ∑ i : Fin k, volume (Metric.boundaryStrip Ω δ ∩ (charts i).subDomain (r_chart i)) :=
            (measure_mono hcov).trans (measure_iUnion_fintype_le volume _)
        _ ≤ ∑ i : Fin k, ENNReal.ofReal (J_arr i * (charts i).M * (charts i).ρ ^ (N - 1) * δ) :=
            Finset.sum_le_sum fun i _ ↦ hpiece i
        _ = ENNReal.ofReal (C_charts * δ) := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ by
              have := (charts i).hρ; have := (charts i).hM; have := hJ_pos i; positivity)]
            congr 1; dsimp only [C_charts]; rw [Finset.sum_mul]
    calc volume.real (Metric.boundaryStrip Ω δ)
        ≤ (ENNReal.ofReal (C_charts * δ)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
      _ = C_charts * δ := ENNReal.toReal_ofReal (mul_nonneg hC_charts_nn hδ.le)
      _ ≤ C_strip * δ := by
          have : C_charts ≤ C_strip := by
            have := le_max_left C_charts (volume.real Ω / δ_small)
            linarith
          exact mul_le_mul_of_nonneg_right this hδ.le
  · push Not at hδ_le
    have hsub : Metric.boundaryStrip Ω δ ⊆ Ω := Metric.boundaryStrip_subset Ω δ
    calc volume.real (Metric.boundaryStrip Ω δ)
        ≤ volume.real Ω := measureReal_mono hsub hΩ_vol_ne_top
      _ = (volume.real Ω / δ_small) * δ_small := by field_simp [hδ_small_pos.ne']
      _ ≤ (volume.real Ω / δ_small) * δ :=
          mul_le_mul_of_nonneg_left hδ_le.le (div_nonneg measureReal_nonneg hδ_small_pos.le)
      _ ≤ C_strip * δ := by
          have : volume.real Ω / δ_small ≤ C_strip := by
            have := le_max_right C_charts (volume.real Ω / δ_small)
            linarith
          exact mul_le_mul_of_nonneg_right this hδ.le

/-- **Integrability of boundary-distance powers** on a bounded `C²` domain `Ω ⊆ ℝ^N` (`1 ≤ N`):
for every `α > -1`, `(Metric.boundaryDist Ω x) ^ α` is Lebesgue integrable on `Ω`. -/
theorem IsC2Domain.integrableOn_boundaryDist_rpow {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {α : ℝ} (hα : -1 < α) :
    IntegrableOn (fun x ↦ (Metric.boundaryDist Ω x) ^ α) Ω volume := by
  obtain ⟨C_strip, hC_strip, hstrip_vol⟩ :=
    IsC2Domain.exists_volume_real_boundaryStrip_le hΩ
  have hΩ_meas : MeasurableSet Ω := hΩ.isOpen.measurableSet
  have hΩ_lt_top : volume Ω < ⊤ := hΩ.isBounded.measure_lt_top
  let f : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ (Metric.boundaryDist Ω x) ^ α
  have hf_meas : Measurable f := (Metric.continuous_boundaryDist Ω).measurable.pow_const α
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ Real.rpow_nonneg (Metric.boundaryDist_nonneg Ω x) α
  let S : Set (EuclideanSpace ℝ (Fin N)) := Metric.boundaryStrip Ω 1
  have hS_meas : MeasurableSet S := Metric.measurableSet_boundaryStrip hΩ_meas 1
  have hS_sub : S ⊆ Ω := Metric.boundaryStrip_subset Ω 1
  have hint_diff : IntegrableOn f (Ω \ S) volume := by
    let D : ℝ := Metric.diam Ω + 1
    have hD_pos : 0 < D := by linarith [Metric.diam_nonneg (s := Ω)]
    let M_out : ℝ := max 1 (D ^ α)
    refine IntegrableOn.of_bound
      ((measure_mono Set.sdiff_subset).trans_lt hΩ_lt_top)
      hf_meas.aestronglyMeasurable M_out ?_
    filter_upwards [ae_restrict_mem (hΩ_meas.diff hS_meas)] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn x)]
    have h1_le : 1 ≤ Metric.boundaryDist Ω x :=
      Metric.le_boundaryDist_of_mem_sdiff_boundaryStrip hx
    have hd_le : Metric.boundaryDist Ω x ≤ D :=
      (Metric.boundaryDist_le_diam_of_isBounded hΩ.isBounded hx.1).trans (by linarith)
    rcases le_total 0 α with hα_nn | hα_np
    · exact (Real.rpow_le_rpow (Metric.boundaryDist_nonneg Ω x) hd_le hα_nn).trans
        (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos zero_lt_one h1_le hα_np).trans_eq
        (Real.one_rpow α) |>.trans (le_max_left _ _)
  have hint_strip : IntegrableOn f S volume := by
    let A : ℕ → Set (EuclideanSpace ℝ (Fin N)) := fun k ↦
      {x ∈ Ω | (1 / 2 : ℝ) ^ (k + 1) ≤ Metric.boundaryDist Ω x ∧
        Metric.boundaryDist Ω x < (1 / 2 : ℝ) ^ k}
    have hA_meas : ∀ k : ℕ, MeasurableSet (A k) := fun k ↦
      hΩ_meas.inter
        ((measurableSet_Ici.preimage (Metric.continuous_boundaryDist Ω).measurable).inter
          (measurableSet_Iio.preimage (Metric.continuous_boundaryDist Ω).measurable))
    have hA_disj : Pairwise fun m n ↦ Disjoint (A m) (A n) := by
      intro m n hmn
      rw [Set.disjoint_left]
      intro x hxm hxn
      rcases lt_or_gt_of_ne hmn with hlt | hgt
      · have hpow : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ (m + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        linarith [hxm.2.1, hxn.2.2]
      · have hpow : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ (n + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        linarith [hxn.2.1, hxm.2.2]
    have hS_eq : S = ⋃ k : ℕ, A k := by
      ext x
      simp only [S, Metric.mem_boundaryStrip_iff, Set.mem_iUnion, A, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hxΩ, hxd_lt1⟩
        have hxd_pos : 0 < Metric.boundaryDist Ω x :=
          Metric.boundaryDist_pos_of_isOpen hΩ.isOpen hΩ.compl_nonempty hxΩ
        obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hxd_pos (by norm_num : (1 / 2 : ℝ) < 1)
        let P : ℕ → Prop := fun m ↦ (1 / 2 : ℝ) ^ (m + 1) ≤ Metric.boundaryDist Ω x
        have hP_ex : ∃ m : ℕ, P m := ⟨k, by
          have : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ k :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)
          linarith⟩
        classical
        let m₀ : ℕ := Nat.find hP_ex
        have hm₀_ge : (1 / 2 : ℝ) ^ (m₀ + 1) ≤ Metric.boundaryDist Ω x := Nat.find_spec hP_ex
        have hm₀_lt : Metric.boundaryDist Ω x < (1 / 2 : ℝ) ^ m₀ := by
          cases hm₀ : m₀ with
          | zero => simpa using hxd_lt1
          | succ n =>
              have hm₀_eq : Nat.find hP_ex = n + 1 := hm₀
              have hnot : ¬ P n := Nat.find_min hP_ex (hm₀_eq ▸ Nat.lt_succ_self n)
              simp only [P, not_le] at hnot
              exact hnot
        exact ⟨m₀, hxΩ, hm₀_ge, hm₀_lt⟩
      · rintro ⟨k, hxΩ, _, hxd_ltk⟩
        have hpow_le : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        exact ⟨hxΩ, hxd_ltk.trans_le hpow_le⟩
    let M₀ : ℝ := max 1 ((1 / 2 : ℝ) ^ α)
    have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let q : ℝ := (1 / 2 : ℝ) ^ (α + 1)
    have hq_nn : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
    have hq_lt1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
    have hshell : ∀ k : ℕ,
        (∫⁻ x in A k, ENNReal.ofReal (f x) ∂volume) ≤
          ENNReal.ofReal (M₀ * C_strip * q ^ k) := by
      intro k
      have hA_sub_strip : A k ⊆ Metric.boundaryStrip Ω ((1 / 2 : ℝ) ^ k) :=
        fun x hx ↦ ⟨hx.1, hx.2.2⟩
      have hvol_Ak : volume (A k) ≤ ENNReal.ofReal (C_strip * (1 / 2 : ℝ) ^ k) := by
        have h1 : volume (A k) ≤ volume (Metric.boundaryStrip Ω ((1 / 2 : ℝ) ^ k)) :=
          measure_mono hA_sub_strip
        have h2 := hstrip_vol (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k)
        have hfin : volume (Metric.boundaryStrip Ω ((1 / 2 : ℝ) ^ k)) ≠ ⊤ :=
          ((measure_mono (Metric.boundaryStrip_subset Ω _)).trans_lt hΩ_lt_top).ne
        calc volume (A k) ≤ volume (Metric.boundaryStrip Ω ((1 / 2 : ℝ) ^ k)) := h1
          _ = ENNReal.ofReal (volume.real (Metric.boundaryStrip Ω ((1 / 2 : ℝ) ^ k))) :=
              (ENNReal.ofReal_toReal hfin).symm
          _ ≤ ENNReal.ofReal (C_strip * (1 / 2 : ℝ) ^ k) := ENNReal.ofReal_le_ofReal h2
      have hf_Ak : ∀ x ∈ A k, f x ≤ M₀ * ((1 / 2 : ℝ) ^ α) ^ k := by
        intro x hx
        have hxd_pos : 0 < Metric.boundaryDist Ω x :=
          Metric.boundaryDist_pos_of_isOpen hΩ.isOpen hΩ.compl_nonempty hx.1
        rcases le_total 0 α with hα_nn | hα_np
        · have h1 : f x ≤ ((1 / 2 : ℝ) ^ k) ^ α :=
            Real.rpow_le_rpow hxd_pos.le hx.2.2.le hα_nn
          have h2 : ((1 / 2 : ℝ) ^ k) ^ α = 1 * ((1 / 2 : ℝ) ^ α) ^ k := by
            rw [one_mul, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
              Real.rpow_mul (by norm_num), Real.rpow_natCast]
          calc f x ≤ 1 * ((1 / 2 : ℝ) ^ α) ^ k := h1.trans_eq h2
            _ ≤ M₀ * ((1 / 2 : ℝ) ^ α) ^ k :=
                mul_le_mul_of_nonneg_right (le_max_left _ _)
                  (pow_nonneg (Real.rpow_nonneg (by norm_num) _) _)
        · have h1 : f x ≤ ((1 / 2 : ℝ) ^ (k + 1)) ^ α :=
            Real.rpow_le_rpow_of_nonpos (pow_pos (by norm_num) _) hx.2.1 hα_np
          have h2 : ((1 / 2 : ℝ) ^ (k + 1)) ^ α = (1 / 2 : ℝ) ^ α * ((1 / 2 : ℝ) ^ α) ^ k := by
            rw [pow_succ', Real.mul_rpow (by norm_num) (pow_nonneg (by norm_num) _),
              ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm (k : ℝ) α,
              Real.rpow_mul (by norm_num), Real.rpow_natCast]
          calc f x ≤ (1 / 2 : ℝ) ^ α * ((1 / 2 : ℝ) ^ α) ^ k := h1.trans_eq h2
            _ ≤ M₀ * ((1 / 2 : ℝ) ^ α) ^ k :=
                mul_le_mul_of_nonneg_right (le_max_right _ _)
                  (pow_nonneg (Real.rpow_nonneg (by norm_num) _) _)
      calc (∫⁻ x in A k, ENNReal.ofReal (f x) ∂volume)
          ≤ ∫⁻ _ in A k, ENNReal.ofReal (M₀ * ((1 / 2 : ℝ) ^ α) ^ k) ∂volume :=
            setLIntegral_mono' (hA_meas k) fun x hx ↦ ENNReal.ofReal_le_ofReal (hf_Ak x hx)
        _ = ENNReal.ofReal (M₀ * ((1 / 2 : ℝ) ^ α) ^ k) * volume (A k) := setLIntegral_const _ _
        _ ≤ ENNReal.ofReal (M₀ * ((1 / 2 : ℝ) ^ α) ^ k) *
              ENNReal.ofReal (C_strip * (1 / 2 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left hvol_Ak zero_le
        _ = ENNReal.ofReal (M₀ * C_strip * q ^ k) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hq_pow : q ^ k = ((1 / 2 : ℝ) ^ α) ^ k * (1 / 2 : ℝ) ^ k := by
              dsimp only [q]
              rw [Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), Real.rpow_one, mul_pow]
            rw [hq_pow]; ring
    have hsum : Summable (fun k : ℕ ↦ M₀ * C_strip * q ^ k) :=
      (summable_geometric_of_lt_one hq_nn hq_lt1).mul_left _
    have hlint_lt_top : (∫⁻ x in S, ENNReal.ofReal (f x) ∂volume) < ⊤ := by
      rw [hS_eq, lintegral_iUnion hA_meas hA_disj]
      calc (∑' k : ℕ, ∫⁻ x in A k, ENNReal.ofReal (f x) ∂volume)
          ≤ ∑' k : ℕ, ENNReal.ofReal (M₀ * C_strip * q ^ k) :=
            tsum_le_tsum (Pi.le_def.mpr hshell)
        _ = ENNReal.ofReal (∑' k : ℕ, M₀ * C_strip * q ^ k) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum).symm
        _ < ⊤ := ENNReal.ofReal_lt_top
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hf_nn)]
    exact hlint_lt_top
  have hunion : S ∪ (Ω \ S) = Ω := Set.union_sdiff_cancel hS_sub
  change IntegrableOn f Ω volume
  rw [← hunion]
  exact hint_strip.union hint_diff

/-- **Sharpness witness for boundary-distance power integrability**: on the `1D` unit interval
`(0, 1) ⊂ ℝ¹`, `x ↦ (Metric.boundaryDist (0, 1) x) ^ α` is not integrable whenever `α ≤ -1`. -/
theorem not_integrableOn_Ioo_zero_one_boundaryDist_rpow {α : ℝ} (hα : α ≤ -1) :
    ¬ IntegrableOn
      (fun x : EuclideanSpace ℝ (Fin 1) ↦
        (Metric.boundaryDist {y : EuclideanSpace ℝ (Fin 1) | 0 < y 0 ∧ y 0 < 1} x) ^ α)
      {y : EuclideanSpace ℝ (Fin 1) | 0 < y 0 ∧ y 0 < 1} volume := by
  intro hint
  let I₁ : Set (EuclideanSpace ℝ (Fin 1)) := {y : EuclideanSpace ℝ (Fin 1) | 0 < y 0 ∧ y 0 < 1}
  let J : Set (EuclideanSpace ℝ (Fin 1)) := {y : EuclideanSpace ℝ (Fin 1) | 0 < y 0 ∧ y 0 < 1 / 2}
  have hJ_sub : J ⊆ I₁ := fun y hy ↦ ⟨hy.1, by linarith [hy.2]⟩
  have hintJ : IntegrableOn
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ (Metric.boundaryDist I₁ x) ^ α) J volume :=
    hint.mono_set hJ_sub
  have hle : ∀ x ∈ J, (x 0) ^ α ≤ (Metric.boundaryDist I₁ x) ^ α := by
    intro x hx
    have h0_not : (0 : EuclideanSpace ℝ (Fin 1)) ∉ I₁ := by simp [I₁]
    have hd_le : Metric.boundaryDist I₁ x ≤ x 0 := by
      calc Metric.boundaryDist I₁ x ≤ dist x 0 := Metric.boundaryDist_le_dist_of_notMem h0_not
        _ = ‖x‖ := dist_zero_right x
        _ = x 0 := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq hx.1.le]
    have hopen : IsOpen I₁ := by
      have heq : I₁ = (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) ⁻¹' Set.Ioo 0 1 := by
        ext y; simp [I₁]
      rw [heq]; exact isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)
    have hne : I₁ᶜ.Nonempty := ⟨0, h0_not⟩
    have hd_pos : 0 < Metric.boundaryDist I₁ x :=
      Metric.boundaryDist_pos_of_isOpen hopen hne (hJ_sub hx)
    exact Real.rpow_le_rpow_of_nonpos hd_pos hd_le (by linarith)
  have hJ_meas : MeasurableSet J := by
    have heq : J = (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) ⁻¹' Set.Ioo 0 (1 / 2) := by
      ext y; simp [J]
    rw [heq]; exact measurableSet_Ioo.preimage (PiLp.continuous_apply 2 _ 0).measurable
  have hint_coord : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ α) J volume := by
    refine hintJ.mono'
      (((PiLp.continuous_apply 2 _ 0).measurable.pow_const α).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hJ_meas] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx.1.le _)]
    exact hle x hx
  let e : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
    (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
  have hemp : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (Fin 1)).comp
      (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm
  have hpre : e ⁻¹' J = Set.Ioo 0 (1 / 2) := by
    ext t; simp [e, J, MeasurableEquiv.funUnique]
  have hint_real : IntegrableOn (fun t : ℝ ↦ t ^ α) (Set.Ioo 0 (1 / 2)) volume := by
    have h1 := (hemp.integrableOn_comp_preimage e.measurableEmbedding).mpr hint_coord
    rw [hpre] at h1
    simpa [Function.comp_def, e, MeasurableEquiv.funUnique] using h1
  have hiff :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)).mp hint_real
  linarith

/-- **Integrability of `|log ρ|`** on a bounded `C²` domain `Ω ⊆ ℝ^N` (`1 ≤ N`):
`x ↦ |Real.log (Metric.boundaryDist Ω x)|` is Lebesgue integrable on `Ω`. -/
theorem IsC2Domain.integrableOn_abs_log_boundaryDist {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω) :
    IntegrableOn (fun x ↦ |Real.log (Metric.boundaryDist Ω x)|) Ω volume := by
  have h1 : IntegrableOn (fun x ↦ 2 * (Metric.boundaryDist Ω x) ^ (-(1 / 2 : ℝ))) Ω volume :=
    (IsC2Domain.integrableOn_boundaryDist_rpow hΩ (by norm_num)).const_mul 2
  have h2 : IntegrableOn (fun x ↦ (Metric.boundaryDist Ω x) ^ (1 : ℝ)) Ω volume :=
    IsC2Domain.integrableOn_boundaryDist_rpow hΩ (by norm_num)
  have hmeas : AEStronglyMeasurable (fun x ↦ |Real.log (Metric.boundaryDist Ω x)|)
      (volume.restrict Ω) :=
    (Real.measurable_log.comp
      (Metric.continuous_boundaryDist Ω).measurable).norm.aestronglyMeasurable
  refine (h1.add h2).mono' hmeas ?_
  filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hxΩ
  have hd_pos : 0 < Metric.boundaryDist Ω x :=
    Metric.boundaryDist_pos_of_isOpen hΩ.isOpen hΩ.compl_nonempty hxΩ
  rw [Real.norm_eq_abs, abs_abs]
  rcases lt_or_ge (Metric.boundaryDist Ω x) 1 with hd_lt1 | hd_ge1
  · have hlog_eq : |Real.log (Metric.boundaryDist Ω x)| =
        Real.log ((Metric.boundaryDist Ω x)⁻¹) := by
      rw [abs_of_neg (Real.log_neg hd_pos hd_lt1), Real.log_inv]
    have hs_pos : 0 < (Metric.boundaryDist Ω x) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_pos_of_pos hd_pos _
    have hsq : ((Metric.boundaryDist Ω x) ^ (-(1 / 2 : ℝ))) ^ 2 =
        (Metric.boundaryDist Ω x)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le,
        show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
    have hlog_le : |Real.log (Metric.boundaryDist Ω x)| ≤
        2 * (Metric.boundaryDist Ω x) ^ (-(1 / 2 : ℝ)) := by
      rw [hlog_eq, ← hsq, Real.log_pow]
      push_cast
      linarith [Real.log_le_sub_one_of_pos hs_pos]
    have hnn2 : 0 ≤ (Metric.boundaryDist Ω x) ^ (1 : ℝ) := Real.rpow_nonneg hd_pos.le _
    exact le_add_of_le_of_nonneg hlog_le hnn2
  · have hlog_le : |Real.log (Metric.boundaryDist Ω x)| ≤ Metric.boundaryDist Ω x := by
      rw [abs_of_nonneg (Real.log_nonneg hd_ge1)]
      linarith [Real.log_le_sub_one_of_pos hd_pos]
    have hnn : 0 ≤ 2 * (Metric.boundaryDist Ω x) ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg zero_le_two (Real.rpow_nonneg hd_pos.le _)
    have hpow1 : (Metric.boundaryDist Ω x) ^ (1 : ℝ) = Metric.boundaryDist Ω x :=
      Real.rpow_one _
    dsimp only [Pi.add_apply]
    rw [hpow1]
    exact le_add_of_nonneg_of_le hnn hlog_le

end StripIntegrability

end TauCeti.PDE
